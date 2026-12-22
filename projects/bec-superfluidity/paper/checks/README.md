# Checks

The proofs in the paper do not depend on computations. These scripts test statements of the paper on small systems and in exact arithmetic. They need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access.

```sh
sh replay.sh
```

A passing run ends with `ALL CHECKS PASSED`.

| Script | What it checks |
|---|---|
| `check_exact.py` | Exact algebra of the fold in Section 2 |
| `check_folding.py` | Proposition 3.1 and the steps of its proof on random small graphs |
| `check_torus.py` | Lemmas 4.1 and 4.2, the line bound (4.2), Theorem 1 and the cost bounds of Section 5.3 on small tori (hard: 72 parameter sets, grid: 16, soft: 12) |
| `crossing_exact.py` | The three-site level crossing example of Section 6 |
| `canonical_projection_exact.py` | The sign obstruction to a fixed-number projection noted in Section 7 |
| `check_source.py` | Remark 4.3, the bound with a source, on rings of 3 to 6 sites (48 parameter sets) |
| `ed.py` | Exact diagonalization code used by the scripts |

The soft-boson runs truncate the particle number. The runs do not test the infinite-volume statements.
