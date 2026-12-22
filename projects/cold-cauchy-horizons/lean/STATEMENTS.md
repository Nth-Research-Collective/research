# Lean 4 statement map

The reference proposition is `Challenge.frozen` in `Challenge.lean`.
The reference compiled before the solution existed. Its SHA-256 is
`3c3221de06afb9e580ea33c7018fc077ec45fd8e2f255234a173748a8c2dc297`.

| Declaration | Paper step | Hypotheses, scope, and limits |
|---|---|---|
| `Challenge.Contact` | Section 4, divergence bound at contact and Riccati inequality | `c ≤ -theta 0`, `theta' ≤ -theta²/n - ric`, and continuous real scalar data on the interval. It assumes these inputs. It does not formalize their geometric derivation. |
| `Challenge.IndexComparison` | Section 4, scalar comparison in the contact proposition | Real differentiable test profile with continuous derivative, endpoint values 1 and 0, and `n,b>0`. Returns the integral index inequality. Proof: `Solution.indexComparison`. |
| `Challenge.IntegralComparison` | Section 4, the proof of (1.1) | Assumes arbitrarily long contact intervals at each `0<c<A/W` and a common nonnegative bound `N` for their negative-part Ricci integrals. Returns `A/W ≤ N`. Proof: `Solution.integralComparison`. |

`Solution.answer` proves the conjunction, which is `Challenge.frozen`. `Check.lean` checks that the exact
proof term has type `Challenge.frozen`. `Control.lean` gives `n=A=W=1`,
`N=2`, `theta(s)=-exp(-s)`, and `ric(s)=-exp(-s)-exp(-2s)`. The proof checks
all long-contact premises together at these parameters. It does not assert
that this scalar example comes from a spacetime.

The statement does not cover causal geometry, graph maximization, the origin
of contact data, example metrics, or the pointwise hyperbolic test.

## Replay

Run `bash lean/replay.sh /path/to/mathlib-project` from the project folder.
Use Lean 4.32.2 and Mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`.
Place `lake` on `PATH`. For a separate workspace, enter this `lean/` directory,
run `lake update`, then run `lake exe cache get`. From that directory, run
`bash replay.sh .`.

The runner checks the toolchain, the Mathlib commit, and the reference hash.
It compiles the reference and proof into a fresh directory. It runs
`Check.lean` in a separate Lean invocation. The only transitive axioms
reported are `propext`, `Classical.choice`, and `Quot.sound`.
