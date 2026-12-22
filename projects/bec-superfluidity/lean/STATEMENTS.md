# Lean statements and replay

`Challenge.frozen : Prop` in `Challenge.lean` is the conjunction of the hard-core version of Theorem 1 and the hard-core version of Proposition 3.1. The file imports only Mathlib. Compilation checks the definitions and types. It does not prove the proposition. The other files prove supporting statements. Section numbers refer to `../paper/paper.pdf`.

| Paper source | Lean definition | Scope and status |
|---|---|---|
| Theorem 1 (hard core), Section 1, with the cooling convention of Section 6 | `Challenge.hardCoreFinite` | Actual dimension `d+1` and side `L+3`. Quantifies over all transverse characters and all phases with a nonzero cosine profile. The cold branch requires existence of both limits and the bound. **Unproved.** |
| Proposition 3.1 (flow inequality), Section 3, restricted to hard-core sites | `Challenge.folding` | Finite connected graph with at least two sites. Ordered pairs. Positive temperature, symmetric nonnegative weights, arbitrary real site energies and source-free antisymmetric flows. **Unproved.** |
| Gibbs trace and response, Section 1.1 | `Challenge.hamiltonian`, `heat`, `expect`, `curvature`, `condensate`, `stiffness` | Physical occupation matrices, matrix exponential, and two scalar derivatives. Proof must establish positivity of the partition trace and differentiability. Lean's totalized log, division and derivative do not serve as proofs of these conditions. |
| Operator-valued flow cost, Section 3 | `Challenge.symmCorr`, `exchange`, `anchorOp`, `flowCost` | Hard-core endpoint value `1/2`, two-copy tensor state and the ordered double anticommutator. Zero-weight edges have flow zero. Nonzero denominators on supported terms must be proved. |
| Finite-matrix trace comparison, Section 2 | `Bec.re_trace_exp_phaseTwist_le` in `PhaseBound.lean` | Kernel-checked for a real generator with nonnegative off-diagonal entries. The phases leave the real diagonal fixed. `PhysicalPhase.lean` identifies the physical two-copy matrices with this generator. |
| Local hard-core basis and bond identities, Section 2 | `Bec.LocalFold.fold_c`, `fold_s`, `fold_number`, `fold_exchange`, `fold_hop_sum`, `fold_hop_cross` in `LocalFold.lean` | Kernel-checked on one and two rungs. Joint support of the two channels is empty for a fixed directed bond. |
| Product basis, Section 2 | `Bec.ProductFold.productBasis_left`, `productBasis_right`, `product_fold_hop_sum`, `product_fold_hop_cross` | Kernel-checked for every finite site type. `Bec.OccupationFold.fold_physical_hop` and `fold_physical_number` identify the frozen occupation operators after reindexing. `BondSupport.lean` gives the global phase assignment. `PhysicalPhase.lean` gives the trace identity. |
| Generator with a distinct phase for each bond and channel | `Bec.BondSupport.bond_tag_unique`, `taggedTwist_eq_phaseTwist`, `taggedTwist_trace_le` | Kernel-checked for arbitrary nonnegative tagged weights and a real diagonal. |
| Physical two-copy partition trace | `Bec.PhysicalPhase.physicalGenerator`, `tagged_physical_trace`, `physical_trace_bound` | Kernel-checked for the physical Hamiltonian in `Challenge.lean`. Common phases on both channels give the square of the physical partition trace. Real traces with arbitrary tagged phases cannot exceed the untwisted trace. `GibbsPath.lean` differentiates both traces. Positive semidefiniteness of the second variation is not formalized. |

## Replay

Lean `4.32.2` (`lean-toolchain`) and Mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c` (`lake-manifest.json`). You need [elan](https://github.com/leanprover/elan) and a network connection for the first two commands. Run all commands from this `lean/` folder.

```sh
lake exe cache get
lake env sh -eu -c '
  t=$(mktemp -d)
  export LEAN_PATH="$t:$LEAN_PATH"
  for m in Challenge LocalFold ProductFold PhaseBound OccupationFold BondSupport PhysicalPhase TraceDerivatives GibbsPath; do
    echo "== $m"
    lean -j1 --root=. -o "$t/$m.olean" "$m.lean"
  done
  echo "REPLAY PASSED"
'
```

The files are built in order. The last one is `GibbsPath.lean`. A passing run ends with `REPLAY PASSED`. The files print the axioms of their declarations. They must be among `propext`, `Classical.choice` and `Quot.sound`. No file uses `sorry`.

SHA-256 of `Challenge.lean`: `29f34cf74768b1b2ea5b0982d00b98e7265952958ccb27e5a6724f98cfdaff6f`.

## What the derivative files cover

`Bec.TraceDerivatives.hasDerivAt_realTrace_exp` gives the first derivative of a trace exponential along any real matrix path. `hasDerivAt_deriv_realTrace_exp` gives the second derivative. `scalar_kernel` checks the divided difference at equal and unequal eigenvalues.

`Bec.GibbsPath.hasDerivAt_partition` and `hasDerivAt_deriv_partition` apply these formulas to the one-copy physical Gibbs trace. The two `taggedPartition` lemmas cover the entry-dependent two-channel trace. `curvature_of_stationary` gives the free-energy curvature when the zero-phase trace is nonzero and its first derivative is zero. These two premises are not yet discharged.

A proof of `Challenge.frozen` and a nondegenerate example of the theorem are not part of this release.
