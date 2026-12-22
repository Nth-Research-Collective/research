# Lean statement map

**Scope:** Only the scalar implication in the proof of the main temperature theorem is machine checked. The geometry and existence of the inputs are not machine checked.

| Paper input or conclusion | Frozen declaration `Challenge.frozen` and proof `Solution.answer` |
|---|---|
| Horizon area `A`, surface gravity `κ`, principal eigenvalue `λ₁`, integrated defects `B,C`, and orientable genus `g_S` | `A κ lam B C : ℝ`, `genus : ℕ` |
| `A,κ>0`, `B,C≥0` | `hA`, `hκ`, `hB`, `hC` |
| Eq. (1.2), including the positive part of the eigenvalue | `hcount : 16 * Real.pi * κ ^ 2 ≤ A * (max lam 0) ^ 2` |
| Eq. (1.3) with `χ(S)=2−2g_S` | `hgb : A * lam = 4 * Real.pi * (1 - (genus : ℝ)) - B - C` |
| Positive principal eigenvalue and genus zero | First and second conjuncts |
| Eq. (1.4), inequality only | Third conjunct |
| Temperature bound `κ² A≤π` | Fourth conjunct |
| Equality forces vanishing defects and `A λ₁=4π` | Final implication |

## Replay

```sh
sh replay.sh
```

The replay needs Elan (`lake`) and network access for the first download of mathlib. It uses Lean 4.32.2 and mathlib at `905b95818eb32af7874a58b427f50c1711a5e96c`.

It compiles the statement and the proof separately, and then compares them in `Check.lean`. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The positive control `Check.schwarzschild_inputs` uses `A=4π`, `κ=1/2`, `lam=1`, `genus=0`, `B=C=0`. The negative control doubles `κ` and shows that the optical premise fails.
