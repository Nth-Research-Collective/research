# Replay package: graph balancing below 7/4

This package holds the Lean 4 source and the Python 3 verifier for the paper *"Graph balancing has a polynomial-time (7/4 − 10^-8)-approximation"* (Nth Research Collective).

## What the replay checks

`lean/Challenge.lean` states the target: for every feasible rational LP point, an orientation exists with every vertex load at most `7/4 - 1/100000000` times the LP bound. `lean/Rounding.lean` defines the executable rounder. `lean/Solution.lean` proves `Solution.round_correct` and `Solution.answer : Challenge.frozen`. `lean/FinalCheck.lean` imports the frozen statement and the solution in a fresh module, checks the type with `example : Challenge.frozen := @Solution.answer`, and runs the rounder on a small feasible instance.

The theorem takes a feasible rational LP point as input. It does not find the LP point or check the polynomial running time. The paper proves those parts.

## Run

Install Git, Elan, and Python 3.11 or later. Put the Elan executables on `PATH`. From this folder, run:

```sh
(cd lean && lake update && lake exe cache get)
sh replay.sh
```

The setup step downloads Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The verifier uses only the Python standard library. It checks the frozen hash of `lean/Challenge.lean`, rejects `sorry`, `admit`, `native_decide`, `unsafe`, new axioms, and code overrides in the source, and builds each Lean module in an empty directory, with the statement first. It requires the axiom reports for `Solution.round_correct` and `Solution.answer` to be exactly `[propext, Classical.choice, Quot.sound]`.

A passing run ends with the line `PASS: Solution.answer inhabits Challenge.frozen.`

If another Lake project already has the same pinned dependencies, run `sh replay.sh --mathlib-project /path/to/project`. The verifier reads that project's dependency cache and uses no proof source from it.

Check the folder contents against the archive with `shasum -a 256 -c ../SHA256SUMS.txt` from this folder's parent.
