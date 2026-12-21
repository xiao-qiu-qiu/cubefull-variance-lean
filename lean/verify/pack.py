"""Package an audited build, validate the file list, extract it and replay the extracted copy."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import tempfile
import zipfile

from build import check_audit, replay, sources
from replay import EXPORT, ROOT, digest


def pack(proof, binaries, guard=nullcontext):
    inventory = json.loads((ROOT / "sources.json").read_text("utf-8"))
    plan = sources()
    if inventory != {name: digest(path) for name, path in plan.items()}:
        raise ValueError("Proof sources differ from the source manifest")
    check_audit((proof / "Audit.log").read_text("utf-8"), plan)
    accepted = (proof / "replay.log").read_text("utf-8")
    if "leanchecker exit 0" not in accepted or digest(proof / EXPORT) not in accepted:
        raise ValueError("Missing clean replay")
    files = {path.relative_to(ROOT).as_posix(): path for path in plan.values()}
    for rel in ("README.md", "LICENSE", "Mathlib-LICENSE", "lean-toolchain", "verify/replay.py",
                "verify/build.py", "verify/pack.py", "sources.json", "dependencies.json"):
        files[rel] = ROOT / rel
    for rel in ("Audit.log", "build.log", "replay.log", EXPORT, Path(EXPORT).with_suffix(".sha256").name):
        files[rel] = proof / rel

    final = proof.parent / (Path(EXPORT).stem + "-4.36.0-kernel.zip")
    if final.exists():
        raise FileExistsError(final)
    staging = Path(tempfile.mkdtemp(prefix="kernel-", dir=proof))
    unpacked = staging / "extracted"
    archive = staging / final.name
    print("Packing", len(files), "files", flush=True)
    with zipfile.ZipFile(archive, "x", zipfile.ZIP_DEFLATED, compresslevel=5) as zf:
        for rel, path in files.items():
            zf.write(path, rel)
    with zipfile.ZipFile(archive) as zf:
        if zf.namelist() != list(files):
            raise ValueError("Unexpected archive member")
        zf.extractall(unpacked)
    for rel, path in files.items():
        if digest(unpacked / rel) != digest(path):
            raise ValueError(f"Extracted file differs at {rel}")
    print("Verified all extracted files", flush=True)
    with guard():
        replay(staging, unpacked / EXPORT, binaries, unpacked / "verify/replay.py")
    (proof / "extracted-replay.log").write_bytes((staging / "replay.log").read_bytes())
    os.rename(archive, final)
    sha = digest(final)
    final.with_suffix(".sha256").write_text(f"{sha}  {final.name}\n", "ascii")
    print(final.name, final.stat().st_size, "bytes", sha, flush=True)
    return final


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="The clean directory produced by build.py")
    parser.add_argument("--bin", type=Path, required=True)
    args = parser.parse_args()
    pack(args.build.resolve(), args.bin.resolve())


if __name__ == "__main__":
    main()
