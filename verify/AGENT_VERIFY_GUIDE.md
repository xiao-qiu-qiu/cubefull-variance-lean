# Verification guide

## Inspect the mathematical statements

Read [the audit](../lean/verify/Audit.lean) and [its recorded output](../lean/Audit.log). Check the order of the quantifiers, definitions used in the signatures, and the boundary cases against the paper. Every theorem in this table has an empty list of universe parameters. Each count is the number of distinct constants used directly in the type. Their source modules lie in Init, Lean, Std or Mathlib.

| Theorem | Standard constants |
|---|---:|
| `Chan.Cubic.solution` | 104 |
| `Chan.Cubic.critical` | 103 |
| `Chan.Cubic.constants` | 84 |
| `Chan.Cubic.integrability` | 99 |

The local audit covered 158 modules, 2,652 declarations and 2,200 theorems. The export includes 47,648 theorem entries across the full proof closure. Its axioms are `Classical.choice, Quot.sound, propext`.

## Independently replay the proof

1. Obtain Python 3.10+ and official Lean 4.36.0, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
2. Download `CubefullVariance-4.36.0-kernel.zip` from the [tagged release](https://github.com/xiao-qiu-qiu/cubefull-variance-lean/releases/tag/v1.0.0). Its SHA-256 is `0c966eceed92f7c9e791258906897a6ae5f3ba59b2b12d3f8c6bc4448fea018b`.
3. Extract it and run the command below from the extracted root. Use a short extraction path on Windows for long module names.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

The standalone script verifies the stream checksum, export version, axioms and named theorem entries. It starts the default Lean kernel checker in an empty working directory with LEAN_PATH unset. For an inventory check alone use `--inspect-only`.

- `CubefullVariance.jsonl` has 466,203,364 bytes. Its SHA-256 is `c811df578416508198a070de6f0e78573db2ef9692419945eb98581418b7d76e`.
- The last messages include `Lean default kernel accepts the solution` and `leanchecker exit 0`.
- Recorded checks are available for the [initial export](../lean/replay.log) and the [extracted copy](../lean/extracted-replay.log).

## Rebuild from the Lean sources

Follow [the build instructions](../lean/README.md) using Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the [package revisions](../lean/dependencies.json) and the [source manifest](../lean/sources.json). A fresh build verifies the statements against the source files. A replay checks the supplied export.
