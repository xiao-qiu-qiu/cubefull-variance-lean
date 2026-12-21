"""Audit the canonical leanexport stream and run Lean's checker in an empty directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EXPORT = "CubefullVariance.jsonl"
TARGETS = [
    "Chan.Cubic.solution",
    "Chan.Cubic.critical",
    "Chan.Cubic.constants",
    "Chan.Cubic.integrability"
]
WITNESSES = [
    "Chan.Cubic.joint_law",
    "Chan.Cubic.critical_law",
    "Chan.Cubic.weighted_variance",
    "Chan.Cubic.weighted_mean",
    "Chan.Cubic.local_law",
    "Chan.Cubic.diagonal_limit",
    "Chan.Cubic.core_tail",
    "Chan.Cubic.small_second",
    "Chan.Cubic.cross_bound",
    "Chan.Cubic.cut_bound",
    "Chan.Cubic.large_energy",
    "Chan.Cubic.moving_spectral",
    "Chan.Cubic.finite_moments",
    "Chan.Cubic.all_moments",
    "Chan.Cubic.gram_clip",
    "Chan.Cubic.short_eighth_of_local",
    "Chan.Cubic.local_fourth_of_radical",
    "Chan.Cubic.radical_fourth",
    "Chan.Cubic.root_action",
    "Chan.Cubic.shift_limit",
    "Chan.Cubic.drift_uniform",
    "Chan.Cubic.count_diff"
]
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def digest(path):
    with path.open("rb") as source:
        state = sha256()
        for block in iter(lambda: source.read(1 << 20), b""):
            state.update(block)
    return state.hexdigest()


def inspect(path):
    expected = path.with_suffix(".sha256").read_text("ascii").split()[0]
    checksum = sha256()
    names = [""]
    axioms, checked = set(), set()
    required = set(TARGETS) | set(WITNESSES)
    theorems = 0
    with path.open("rb") as stream:
        header = stream.readline()
        checksum.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Unexpected Lean or export version")
        for line in stream:
            checksum.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            item = json.loads(line)
            if "in" in item:
                if item["in"] != len(names):
                    raise ValueError("Nonconsecutive name table")
                part = item.get("str", item.get("num"))
                prefix = names[part["pre"]]
                token = str(part.get("str", part.get("i")))
                names.append(f"{prefix}.{token}" if prefix else token)
            elif "axiom" in item:
                entry = item["axiom"]
                name = names[entry["name"]]
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                theorems += 1
                entry = item["thm"]
                name = names[entry["name"]]
                if name in required:
                    if "value" not in entry or entry.get("isUnsafe") or name in checked:
                        raise ValueError(f"Invalid theorem {name}")
                    if name in TARGETS and entry.get("levelParams"):
                        raise ValueError(f"Unexpected universe parameters on {name}")
                    checked.add(name)
    if checksum.hexdigest() != expected.lower():
        raise ValueError("SHA-256 mismatch")
    if not axioms <= AXIOMS or checked != required:
        raise ValueError(f"Axioms {axioms}, missing theorems {required - checked}")
    print("SHA-256", checksum.hexdigest())
    print(path.stat().st_size, "bytes,", theorems, "theorem entries")
    print("Targets", ", ".join(TARGETS))
    if WITNESSES:
        print("Proof dependencies", ", ".join(WITNESSES))
    print("Axioms", ", ".join(sorted(axioms)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", nargs="?", type=Path, default=ROOT / EXPORT)
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 binary directory")
    parser.add_argument("--inspect-only", action="store_true")
    args = parser.parse_args()
    path = args.export.resolve(strict=True)
    inspect(path)
    if args.inspect_only:
        return
    checker = shutil.which("leanchecker", path=str(args.bin.resolve()) if args.bin else None)
    if not checker:
        parser.error("Provide Lean 4.36.0 with --bin")
    with tempfile.TemporaryDirectory(prefix="lean-replay-") as empty:
        env = {"LEAN_NUM_THREADS": "1", "TMPDIR": empty, "HOME": empty}
        if os.name == "nt":
            system = os.environ["SystemRoot"]
            env.update(SystemRoot=system, PATH=str(Path(system) / "System32"),
                       USERPROFILE=empty, TEMP=empty, TMP=empty)
        print("Empty working directory, LEAN_PATH unset, leanchecker --from-export", flush=True)
        result = subprocess.run([Path(checker).resolve(), "--from-export", path],
                                env=env, cwd=empty, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "Lean default kernel accepts the solution" not in result.stdout:
            raise RuntimeError("Missing kernel acceptance message")
    print("leanchecker exit 0")


if __name__ == "__main__":
    main()
