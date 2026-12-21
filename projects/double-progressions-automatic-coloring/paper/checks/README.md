# Checks: double progressions in automatic colorings

These checks cover the paper "A 22-color automatic coloring avoids double triples, and a binary automatic coloring avoids double quadruples" (Nth Research Collective).

## Python checks (standard library only)

Run from this folder:

```sh
sh replay.sh
```

The script checks every finite certificate for the two explicit colorings. It also rejects four deliberately corrupted tables. The last line of a passing run is:

```text
Controls: 10912 local ranks, digit and descent checks, four corruptions rejected
```

The digit tests at selected indices are controls only. The proof of infinite avoidance is in the paper and in the Lean build.

## Credit for the tables

`replay/tables.json` reproduces the arrays `G` and `T` of Chunqing Liu and Chuyu Liu, [Hexagon 2612.04047v1](https://hexagonmath.org/abs/2612.04047v1), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The values are unchanged. The JSON grouping is new. This construction uses the arrays for every seed letter from 0 through 30.

## Lean 4 build

Toolchain: `leanprover/lean4:v4.34.1`. The build uses only `Std` and no Mathlib. Run from this folder:

```sh
bash lean/build.sh
```

The script builds `lean/Challenge.lean` before it imports the solution. It then compiles `candidate/DoubleAP.lean` and `lean/Solution.lean`, and checks `example : Challenge.frozen := @Solution.answer` in `lean/Audit.lean`. The axioms of `Solution.answer` are `propext`, `Classical.choice`, and `Quot.sound` only. `lean/BUILD.md` records the build that was run for this paper.
