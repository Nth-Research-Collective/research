# Verification package for *The Sharp Separator Constant in Simon's Inequality for the Potts and Random-Cluster Models Is q^(k−1)/k for Every Real q > 2*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access. The checks use exact integer and exact rational arithmetic and 28-digit directed decimal floating-point arithmetic.
- Optional, for the Lean 4 check: `elan` and `lake`, plus network access to fetch the Mathlib cache.

## Replay the Python checks

From the repository root:

```sh
sh projects/potts-separator-sharp/paper/checks/replay.sh
```

A passing run ends with `PASS`.

The script verifies the exact Fortuin-Kasteleyn and Potts enumerations on the four-cycle at q = 9, v = 1 (ratio 12788/12769 > 1), the three-terminal identities on small cliques, the enclosure of the ratio for the 4,804-vertex graph at q = 3, v = 1/872, and exact rational cross-checks of the gluing, wiring-tilt, series-parallel, coloring, deletion-credit and wired-tree identities.

## Replay the Lean 4 check (optional)

The folder `lean/` is a standalone Lean 4 project. The toolchain is pinned in `lean/lean-toolchain` and Mathlib in `lean/lake-manifest.json`. Only the two finite counterexamples to coefficient 1 are formalized: the four-cycle and the 4,804-vertex graph.

```sh
(cd projects/potts-separator-sharp/paper/checks/lean && lake exe cache get)
sh projects/potts-separator-sharp/paper/checks/verify_lean.sh
```

Each check file prints `Solution.answer : Challenge.frozen` and the axioms `[propext, Classical.choice, Quot.sound]`.

The checks cover finite claims. They do not prove the general theorems. The paper proves them.
