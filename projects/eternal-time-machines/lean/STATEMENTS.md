# What Lean checks

Run `LEAN_PROJECT=<dir> bash lean/replay.sh`. Here `<dir>` is any Lake project that has the toolchain and mathlib commit below. The checked toolchain is Lean 4 v4.32.2. The checked mathlib commit is `905b95818eb32af7874a58b427f50c1711a5e96c`.

| Statement in paper/eternal-time-machines.tex | Reference declaration | Proof declaration |
|---|---|---|
| Equation (17), label `eq:Lflat`. For all real `s ≥ 1` and `0 ≤ w ≤ 1`, the flat-base polynomials satisfy `0 < D(s,w)` and `4C(s,w) < 6400D(s,w)^2`. | `Challenge.flat` | `Solution.flatMargin` |
| Equation (20), label `eq:Lwarp`, with `x` written as `ξ`. For all real `0 ≤ x,w ≤ 1`, the warped-base functions satisfy `max(6x,9x−A(x)) < U(x,w)/2 − sqrt(V(x,w))`. The endpoint `x=1` includes the asymptotic limit. | `Challenge.warped` | `Solution.warpedMargin` |

The exact definitions of `D,C,A,U,V` are `Challenge.flatD`, `Challenge.flatC`, `Challenge.warpA`, `Challenge.warpU`, and `Challenge.warpV`. They use the polynomials and rational function in Section 4 of the paper, including the amplitudes 80 and 16. `A` has denominator `1+x>0` throughout its domain. The two quantified domains contain the nondegenerate points documented and checked in `Verify.lean`.

`Challenge.lean` compiled before `Solution.lean` existed. The source SHA-256 is `c93b570cc3b66ca6e5a9e9bdc3369850101bcb98657a7cc78bbe1b52f54fe812`. The original compiled reference is `Challenge.olean` with SHA-256 `b04439e4f11e1321d36b11fcafb5b2e9a276be1424a49c7df2ec7c76f6cc11b7`. The local replay rebuilt it with the same hash. `Verify.lean` imports the two separately compiled modules. It checks `example : Challenge.frozen := @Solution.answer`. The source SHA-256 of `Solution.lean` is `fb66bfbe5b9afc717b228ceba7dedcf55bec45ea89caecb947b0d425501b149f`.

The first reference compile failed because the two functions that use division by a real number require `noncomputable`. The corrected reference uses a `noncomputable section`. It did not change the function bodies or propositions. The replay lists only `propext`, `Classical.choice`, and `Quot.sound` for each result. The local sources introduce no axioms, unsupported code overrides, instances, or custom syntax. The replay treats warnings as errors. The Lean negative control rejects the flat amplitude 16 at `(s,w)=(3,0)`.

Lean checks the all-point scalar sufficient inequalities. It does not formalize Lorentzian curvature, the identification of these functions with the metric components, the cone argument, or the global properties. It does not check the circular theorem, dichotomy, or exterior gluing. The paper proves these steps.
