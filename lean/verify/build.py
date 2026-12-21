"""Build the sources with Lean 4.36.0, audit every local declaration and replay the export."""
import argparse
from contextlib import nullcontext
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from replay import EXPORT, ROOT, TARGETS, digest

LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
FLAGS = ["-j1", "-M6144", "--tstack=65536", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
HAS_ABC = False


def sources():
    files = {p.stem: p for p in sorted((ROOT / "src").glob("*.lean"))}
    files["Audit"] = ROOT / "verify/Audit.lean"
    graph = {}
    for name, path in files.items():
        code = path.read_text("utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b", code):
            raise ValueError(f"Review source {name}")
        imports = re.findall(r"^import\s+(\S+)", code, flags=re.M)
        graph[name] = []
        for mod in imports:
            if mod in files:
                graph[name].append(mod)
            elif mod.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init"}:
                raise ValueError(f"Unknown dependency {mod}")
    return {m: files[m] for m in TopologicalSorter(graph).static_order()}


def check_audit(text, modules):
    audited = set(re.findall(r"^Audited (\S+) ", text, flags=re.M))
    expected = set(modules) - {"Audit"}
    if audited != expected:
        raise ValueError(f"Unexpected module inventory {audited ^ expected}")
    for name in TARGETS:
        if f"Native type {name} " not in text or f"'{name}' " not in text:
            raise ValueError(f"Missing type or axiom audit for {name}")


def check_versions(binaries, packages):
    spec = json.loads((packages.parent.parent / "lake-manifest.json").read_text("utf-8"))
    revisions = {p["name"]: p["rev"] for p in spec["packages"]}
    expected = json.loads((ROOT / "dependencies.json").read_text("utf-8"))
    if revisions.get("mathlib") != MATHLIB or expected["lean"] != LEAN:
        raise ValueError("Unexpected dependency pin")
    for name, rev in expected["packages"].items():
        if revisions.get(name) != rev:
            raise ValueError(f"Unexpected revision for {name}")
    version = subprocess.check_output([binaries / "lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version or LEAN not in version:
        raise ValueError(version)
    roots = [packages / name / ".lake/build/lib/lean" for name in expected["packages"]]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))}
    env.update(LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1")
    return version, env


def replay(directory, export, binaries, script=None):
    script = script or ROOT / "verify/replay.py"
    cmd = [sys.executable, "-I", "-B", script, export, "--bin", binaries]
    with (directory / "replay.log").open("wb") as log:
        result = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, cwd=directory)
    output = (directory / "replay.log").read_text("utf-8", errors="replace")
    print(output, flush=True)
    result.check_returncode()
    if "Lean default kernel accepts the solution" not in output or "leanchecker exit 0" not in output:
        raise ValueError("Missing kernel acceptance message")


def build(directory, binaries, packages, guard=nullcontext):
    version, env = check_versions(binaries, packages)
    plan = sources()
    inventory = {name: digest(path) for name, path in plan.items()}
    if inventory != json.loads((ROOT / "sources.json").read_text("utf-8")):
        raise ValueError("Local source manifest mismatch")
    directory.mkdir(parents=True, exist_ok=True)
    fresh = Path(tempfile.mkdtemp(prefix="clean-", dir=directory))
    print(fresh, flush=True)
    objects = fresh / "objects"
    objects.mkdir()
    env["LEAN_PATH"] = os.pathsep.join([str(objects), env["LEAN_PATH"]])
    with (fresh / "build.log").open("w", encoding="utf-8", newline="\n") as log:
        print(version, f"Mathlib {MATHLIB}", " ".join(FLAGS), sep="\n", file=log)
        for index, (name, path) in enumerate(plan.items(), 1):
            with guard():
                print(f"{index}/{len(plan)} {name}", flush=True)
                start = time.monotonic()
                result = subprocess.run(
                    [binaries / "lean", *FLAGS, "-o", objects / (name + ".olean"), path.name],
                    cwd=path.parent, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (fresh / (name + ".log")).write_bytes(result.stdout)
            if result.returncode or (result.stdout and name != "Audit"):
                sys.stdout.buffer.write(result.stdout)
                raise RuntimeError(f"Unexpected compiler output or failure for {name}")
            if name == "Audit":
                audit = result.stdout.decode("utf-8")
                check_audit(audit, plan)
                for line in audit.splitlines():
                    if "modules," in line or "Axiom union" in line:
                        print(line, flush=True)
            print(f"PASS {name} {time.monotonic() - start:.1f}s", file=log, flush=True)
    if plan != sources() or any(digest(plan[m]) != inventory[m] for m in plan):
        raise RuntimeError("Sources changed during compilation")
    export = fresh / EXPORT
    with guard(), export.open("xb") as out:
        subprocess.run([binaries / "leanexport", "Audit", "--", *TARGETS],
                       cwd=fresh, env=env, stdout=out, check=True)
    sha = digest(export)
    export.with_suffix(".sha256").write_text(f"{sha}  {EXPORT}\n", "ascii")
    print("Exported", export.stat().st_size, "bytes", sha, flush=True)
    with guard():
        replay(fresh, export, binaries)
    return fresh


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True,
                        help="A .lake/packages directory with compiled pinned dependencies")
    args = parser.parse_args()
    build(args.out.resolve(), args.bin.resolve(), args.packages.resolve())


if __name__ == "__main__":
    main()
