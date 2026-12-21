# The variance of cube-full numbers in short root intervals

## Statement and kernel audit

The proof sources are in src. Inspect the following declarations and compare their types with Audit.log. The separate verify/Audit.lean checks each public target's type for references to local constants, checks all local declarations for postulates and limits their transitive axioms to propext, Classical.choice and Quot.sound.

- `Chan.Cubic.solution`
- `Chan.Cubic.critical`
- `Chan.Cubic.constants`
- `Chan.Cubic.integrability`

Run from the extracted release directory with Python 3.10+ and official Lean 4.36.0 binaries.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

The script reads the export digest, theorem inventory and axioms. It then invokes leanchecker --from-export with an empty working directory and LEAN_PATH unset. Check both the kernel acceptance message and exit code zero.

## Build from source

Prepare a Lake project with the revisions in dependencies.json and its compiled dependencies. Pass the project's .lake/packages directory and the Lean binary directory, including leanexport and leanchecker. The build creates a fresh clean-* directory under the output path. Replace clean-XXXX in the packaging command with its actual name.

```sh
python -B verify/build.py --bin /path/to/lean-4.36.0/bin --packages /path/to/project/.lake/packages --out build
python -B verify/pack.py build/clean-XXXX --bin /path/to/lean-4.36.0/bin
```

The source manifest uses LF line endings. Regeneration can change export ordering. Verify the digest paired with the specific export and compare the public theorem statements.
