# Lean statements and proofs

Each paper statement is fixed in a `Challenge*.lean` file, which imports no solution file. A second file proves it.

| File | Contents | SHA-256 |
|---|---|---|
| `Challenge.lean` | Theorem 1 and Proposition 3.1, hard-core sites | `29f34cf74768b1b2ea5b0982d00b98e7265952958ccb27e5a6724f98cfdaff6f` |
| `ChallengeSoft.lean` | Proposition 3.1 with soft sites | `3490b1665400f3d077c8a1713f59ed8c1106fadf192b4dc2282d353aff516677` |
| `ChallengeLimit.lean` | Theorem 2 | `5e3b4ea0f56c772cb6939408bfad78f35473abd60ac27d453403713dfd50e7b2` |
| `ChallengeLemmas.lean` | Lemmas 4.1 and 4.2 | `b7d0b9dd61a8a76f415f5bfc81d5782227c81599b02177dbca0a1e2a5588a549` |
| `ChallengeCooled.lean` | Lemma 4.2 at `beta = infinity`, and Theorem 1 with the definitions of Theorem 2 | `7dcd2b6b0f423b63260ab25eb3383b39ecf365a1ec99bfec0853e24f01937ad2` |

`ChallengeLemmas.lean` and `ChallengeCooled.lean` were written after the corresponding proofs.
No human referee has checked the comparison between these statements and the paper.

## Status

| Paper statement | Lean statement | Lean proof | Status |
|---|---|---|---|
| Theorem 1 (hard core), positive temperature and cooled | `Challenge.hardCoreFinite` | `Bec.hardCoreFinite` in `Main.lean` | Proved |
| Proposition 3.1 (flow inequality), every site hard core | `Challenge.folding` | `Bec.Flow.folding` in `FlowMain.lean` | Proved |
| Lemma 4.2 at `beta = infinity` | `ChallengeCooled.productCooled` | `Bec.Cooled.productCooled` in `CooledMain.lean` | Proved |
| Theorem 1 with the definitions of Theorem 2 at `U = infinity`, `0 < beta <= infinity` | `ChallengeCooled.hardCoreUnified` | `Bec.Cooled.hardCoreUnified` in `CooledMain.lean` | Proved |
| Both together | `Challenge.frozen` | `Bec.frozen` in `Main.lean` | Proved |
| Proposition 3.1 as stated: any mix of soft and hard-core sites | `ChallengeSoft.folding` | `Bec.Soft.folding` in `SoftMain.lean` | Proved |
| Theorem 2 (every positive repulsion), parts (a) and (b), and the remarks on the density slope | `ChallengeLimit.everyRepulsion` | `Bec.Soft.everyRepulsion` in `SoftLimit.lean` | Proved |
| Lemma 4.1 (coordinate monotonicity), hard or soft, `0 < beta <= infinity` | `ChallengeLemmas.monotonicity` | `Bec.Soft.monotonicity` in `SoftLemmas.lean` | Proved |
| Lemma 4.2 (product inequality) and its second form at a hard-core site, `0 < beta < infinity` | `ChallengeLemmas.product` | `Bec.Soft.product` in `SoftLemmas.lean` | Proved |

## What Lean does not check

- The explicit constant `kappa^4/(2 r^3)` for Theorem 2(a). Lean proves that the limit inferior is positive.
- That `n_s(k)` does not depend on `alpha`.
- That `V n_0` is the largest eigenvalue of the one-particle density matrix.
- The upper bound `2 exp(-32)` on the constant of Theorem 1, and Remark 4.3 (the bound with a source).
- The sector curvature formulas and the three-site example of Section 6.
- The remarks of Section 7.
- Condensation. It is a hypothesis of Theorem 2, and no module proves it for a model.

## Axioms

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for each proved row.
`Challenge.folding` covers only the case of Proposition 3.1 with no soft site. `ChallengeSoft.folding` covers the full proposition.

## Comparison with the paper

| Paper | Lean |
|---|---|
| `d >= 1`, `L >= 3` | Actual dimension `d+1` and side `L+3`, for all natural `d` and `L` |
| Hamiltonian (1.1) at `U = infinity` | `hamiltonian` on `X -> Bool` with weight `t` on each nearest-neighbour bond and site energy `-mu` |
| Profile `a(x) = cos(k.x + alpha)`, `k_1 = 0`, nonzero | `profile q alpha`, `q 0 = 0`, `0 < normSq` |
| Phase on the hop from `x` to `x+e_1`, conjugate on its adjoint | `torusPhase` |
| `n_0 = V^{-1} sum_r G(r)` | `condensate`, the average of `corr` over ordered pairs |
| `n_s(k) = F''(0) / (2t sum a^2)` | `stiffness`, two scalar derivatives of the free energy |
| `beta = infinity`: Hessian first, then cooling | Existence of both limits, then the bound for the limits |
| Midpoint cost `D_B` and `S_xx = 1/2` | `flowCost`, `symmCorr` |

### Proposition 3.1 with soft sites (`ChallengeSoft.lean`)

| Paper | Lean |
|---|---|
| Finite connected graph, site energies, positive site repulsion, hard-core sites allowed | `hard : X -> Bool`, `U x > 0`, `v x` real, connected support of `w` |
| Fock space | `Config`: occupations in the natural numbers, at most one on a hard-core site |
| Traces | Sums over the finite blocks of fixed total number, `Sector` for one copy and `Sector₂` for two |
| `b_x`, `b_x^dagger b_y` | Matrix elements `ann` and `hop` in the occupation basis |
| `S_xx = 1/2` or `G_xx + 1/2`, `S_xy = G_xy` | `symmCorr` |
| `D_B` with the anchor weights | `costTerm`, `flowCost` |
| Existence of the traces and derivatives | `WellPosed`, proved together with the inequality |

### Theorem 2 (`ChallengeLimit.lean`)

| Paper | Lean |
|---|---|
| `0 < U <= infinity`, `0 < beta <= infinity` | Extended nonnegative reals. `U = infinity` makes every site hard core |
| Value at `beta = infinity` | `thermal`: the cooling limit at fixed volume. `Defined` states that each limit exists |
| `G(r)`, `n_0`, the other Fourier modes | `green`, `condensate`, `mode`. `Defined` states translation invariance of `G` |
| `n_s(k)`, `min` over `k_1 = 0` | `stiffness`, `minStiffness` over every nonzero profile, for every `alpha` |
| `p_Lambda(mu)`, at zero temperature `-min spec(H)/V` | `pressure`, `levels`. `Defined` states that the lowest level exists |
| `rho_+`, the infimum of upper limits of secants | `densitySlope`, and a proof that it is a real number |
| `L` tends to infinity | Any filter below `atTop`. This includes every subsequence |
| Right derivative of the thermodynamic pressure, density at differentiable points | Last clause of `everyRepulsion` |

`Challenge.lean` models hard-core bosons with matrices on the sets of occupied sites. `HardBridge.lean` proves that its correlation, condensate
and stiffness equal those of `ChallengeLimit.lean` at `U = infinity`, for every `beta > 0`.

`Challenge.folding` asks for at least two sites. `Bec.Flow.flow_inequality` proves the inequality without that condition.

## Nondegenerate examples

- `Bec.Example.hardCore_example`: on the ring with three sites at `t = mu = 1`, a positive `beta` satisfies all hypotheses with `n_0 > 1/3`.
- `Bec.Example.folding_example`: on every torus the uniform flow satisfies the hypotheses, and the right side is not zero.

- `Bec.ExampleSoft.mixed_example`: a triangle with one hard-core site and two soft sites. The product of curvature and cost is at least 648.
- `Bec.ExampleSoft.transverse_profile`: in dimension at least two, a nonzero transverse wave vector has a nonzero profile.
- `Bec.ExampleSoft.minStiffness_lt_top`: the minimum in Theorem 2 runs over a nonempty set.

`hardCore_example` has dimension one and wave vector zero.

## Proof map

| Step in the paper | Module |
|---|---|
| Local fold, product fold, bond phases | `LocalFold`, `ProductFold`, `OccupationFold`, `BondSupport`, `PhysicalPhase` |
| Trace comparison | `PhaseBound` |
| Trace derivatives and Duhamel form | `TraceDerivatives`, `GibbsPath`, `Kernel` |
| Number conservation, endpoint identities, mixed term | `SiteAlgebra`, `Gibbs`, `Pairing`, `FoldMap`, `Flow` |
| Proposition 3.1, hard core | `FlowMain` |
| Half bound, product inequality, cost bound | `Corr` |
| Lemma 4.1 (coordinate monotonicity), hard core | `Reflect`, `MirrorFold`, `MirrorMain`, `TorusGeom`, `TorusCorr` |
| Constants of Theorem 1 | `TorusBound`, `TorusFlow` |
| Cooling | `Cooling` |

Proposition 3.1 with soft sites uses these modules in order.

| Step | Module |
|---|---|
| Ladder operators on the occupation space and number shifts | `SoftOps`, `SoftBlock` |
| Quarter rotation of two copies, its signs and phases | `SoftFold`, `SoftPhase` |
| Disjoint supports of the two channels | `SoftSupport` |
| Folded Hamiltonian in one sector | `SoftLevel` |
| Second variation in one sector | `SecondVar`, `SoftQuad` |
| Bounds that justify the sector sums and derivatives | `SoftBound`, `SoftDeriv` |
| Factorization of two-copy traces | `SoftCopy`, `SoftSum` |
| Correlations, their symmetry and positivity | `SoftCorr`, `SoftValues` |
| Mixed term, cost and discriminant | `SoftTotals`, `SoftMain` |

Theorem 2 uses these modules in order.

| Step in the paper | Module |
|---|---|
| Lemma 4.1 with soft sites | `SoftRotate`, `SoftMirror`, `SoftPerm`, `SoftMirrorMain` |
| Lemma 4.2, two-copy expectations, sums over anchors | `SoftWords`, `SoftSector`, `SoftPerm2`, `SoftLemmas` |
| Section 5.1: density cutoff | `SoftHom` |
| Section 5.1: pressure bound. Section 5.4: second moment | `SoftPressure` |
| Section 5.2: positive average gives a pointwise lower bound | `TorusShape` |
| Section 5.3: cost of the spread-out flow, seminorm, replacement of the anchor weights | `SoftCost`, `SoftAverage`, `SoftFlat`, `SoftSpread`, `SoftMoment` |
| Stiffness bound on the torus, constants at finite volume | `SoftTorus`, `SoftFinite` |
| Constants uniform in the volume and in `beta` | `SoftUniform` |
| Cooling at fixed volume with all particle numbers | `SoftCool`, `SoftCoolCurv` |
| Fourier sums and the variance bound for part (b) | `TorusFourier` |
| Positive correlation matrix, density as subgradient of the pressure, hard-core conversion | `SoftGreen` |
| Limits at one volume | `SoftThermal` |
| Theorem 2 | `SoftLimit` |
| Lemma 4.2 at zero temperature | `SoftLemmasCool` |
| The two hard-core models agree | `HardBridge` |
| Statements of `ChallengeCooled` | `CooledMain` |

The cooling proof differs from the paper. The paper uses a simple ground state in each number sector.
The Lean proof uses the nonnegative curvature: the term that grows with `beta` has a nonpositive coefficient, so it must vanish.

## Replay

Lean `4.32.2`, Mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`. Run these commands in this folder.

```sh
lake exe cache get
CLEAN=1 sh build.sh
```

The script compiles the modules listed in `MODULES` one at a time and prints the axioms of the main declarations.
`sh record_build.sh LOG` runs the same clean build into an empty directory and records the Lean version, the Mathlib
commit, the SHA-256 of the Lake files and of every source, a search for forbidden constructs and the exit code.
`build-20261222.log` is that record for all 77 modules.

The numerical and exact-arithmetic checks of the paper are separate from the Lean build. They need Python 3.10 or later
and the standard library only. From the project folder, run:

```sh
sh paper/checks/replay.sh
```
