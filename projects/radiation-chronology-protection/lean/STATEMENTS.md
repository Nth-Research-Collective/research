# What Lean checks

Run `LEAN_PROJECT=<dir> bash lean/replay.sh`. Here `<dir>` is any Lake project with the toolchain and mathlib commit below. Inside the research repository the default is `formal/lean_project`. The checked toolchain is Lean 4 v4.32.2. The checked mathlib commit is `905b95818eb32af7874a58b427f50c1711a5e96c`.

| Statement in the paper | Reference declaration | Proof declaration |
|---|---|---|
| Theorem 4, equation (1.5) | `Challenge.spreading` | `Solution.spreading_proof` |
| Theorem 4, equation (1.6) | `Challenge.sharp` | `Solution.sharp_proof` |

Correspondence of the hypotheses (`Challenge.IsBeam R A A'`):

- `deriv_A`, `deriv_A'`: `A'` is the derivative of `A` and `-(R A)` is the derivative of `A'` at every `s >= 0`, entry by entry. At `s = 0` the derivative is one-sided. This is `A'' + R A = 0` on `[0,oo)`.
- `symm`, `nec`: `R(s)` is symmetric and `tr R(s) >= 0` for `s >= 0`.
- `vertex`, `noConj`: `A(0) = 0`, and `det A(s) != 0` for `s > 0`.
- `nrm` is the Euclidean norm on R^2. The operator norm bound (1.5) is stated for every vector `x`. The lower bound (1.6) is stated with a vector `x` of positive norm. Both are equivalent to the operator norm statements.
- No continuity of `R` is assumed in Lean.

`Challenge.lean` was compiled before `Solution.lean` existed (`freeze.log`). `Verify.lean` imports both compiled modules, checks `example : Challenge.frozen := @Solution.answer`, and shows that a beam with all hypotheses exists. `replay-v1.log` lists the axioms: `propext`, `Classical.choice`, `Quot.sound`. Warnings are errors in the replay. The first compile runs of `Solution.lean` had errors in single steps. No statement was changed after the freeze.

Lean does not check the relation of Theorem 4 to light beams, Raychaudhuri's equation on a spacetime, or Theorems 1, 2 and 3.
