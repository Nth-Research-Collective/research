# Scattering certificate inventory

Run `sh REPLAY.sh` from this directory to download the ZIP from the published Zenodo record.
To use a copy you already downloaded, pass its path to `sh REPLAY.sh`. This command checks both archive hashes.
The command requires `uv`, Python 3.12, a C++17 compiler named `g++`, and network access or a prepared `uv` cache.
It pins SymPy 1.14.0 and mpmath 1.3.0.
The validated integration requires IEEE 754 binary64, correctly rounded square roots, nearest rounding, and gradual underflow.
The archive replay records the compiler and flags.

| Certificate | Replay | Boundary |
|---|---|---|
| Round 5 | Original `replay.py` in the pinned input ZIP | All 16 transcripts and three regenerated files. The reviewed proof scope is `Major-Theorem.md` lines 1–757 only. |
| Ball, chord, and flux | `check_round5_knot_flux.py` | Exact independent diagram and flux checks. |
| Exact trefoil | `check_round5_exact_knot_type.py` | Both original body-1 closures. |
| Case 3 | `replay_round5_case3_flight.py --check-chord` | Determinant 5 on a finite-return patch, not a late-return band or an exact knot type. |
| Radial flux strip | `check_round5_radial_flux_excision.py` | The strip bound is not a full-population asymptotic. |
| Inverse cube | `check_concentration_primitive.py`, Round 3 `checks.py` | Finite symbolic controls. The analytical argument is in `notes/inverse-cube.md`. |
| Period upper law | `check_period_knot_controls.py`, Round 3 `checks.py` | The bound has a qualitative constant. The argument is in `notes/period-upper.md`. |

The original knot forms before the long excursion. The checks do not establish a knot-dependent tail exponent.
The Round 3 full recursion is not evaluated. No O231 sharpness or KAM claim is in scope.
The selected original Round 3 proof sections are in `round3/scoped-source.md`.
The `notes` directory contains the supporting proof notes for each added certificate.
No Lean certificate is included. Computation does not replace review of the analytical proof.
The pinned Round 5 ZIP retains other material for its full existing replay. That material is not part of the reviewed claim.
Replay uses scratch space and does not modify either pinned input archive.
