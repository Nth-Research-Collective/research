# Replay package: primitive permutation groups and two nonsingleton fibres

This package provides the standalone Python 3 standard-library checks and Lean 4 build instructions for the paper *"Primitive permutation groups synchronize every singular map with at most two nonsingleton fibres"* (Nth Research Collective).

## 1. Python 3 finite controls and counting checks (stdlib only)

```sh
python3 -I replay/verify.py
```

This checks:
1. Degree-4 positive control: `A_4` with kernel type `(2, 2)` synchronizes (`min rank 1`, witness word `f ∘ (1 2 3) ∘ f`).
2. Degree-4 negative control: imprimitive `C_4` with the same map has `min rank 2`.
3. Degree-9 grid remark: `S_3 wr S_2` (order 72) with the rank-3 Latin-square map `(i, j) -> (0, i + j mod 3)` fails to synchronize (`min rank 3`), and every singular element of the generated monoid satisfies the graph, induced-edge, palette, and three-colour separation identities.

No finite enumeration is used to prove the universal theorem.

## 2. Lean 4 end-to-end verification

Pinned toolchain: `leanprover/lean4:v4.34.1` with Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
bash lean/build.sh
```

This compiles `lean/Challenge.lean` first (Mathlib imports only), builds `TwoFibresCore.lean` and `lean/Solution.lean` (`Solution.answer : Challenge.frozen.{u}`), verifies the separate type match in `lean/Match.lean`, and prints axioms for `Solution.answer` (`[propext, Classical.choice, Quot.sound]` only, no `sorry`, no `native_decide`).

## Run from this folder

`sh replay.sh` runs the Python checks with the standard library only. A passing run prints two `PASS` lines. The last line starts with `PASS: degree-9 grid`.

The Lean build needs the `elan` toolchain manager and the pinned Mathlib. Run it from a `candidate/` folder where `lake update` has fetched Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Then run `bash lean/build.sh` from this folder. `lean/BUILD.md` records the output of the build that was run for this paper.
