# Finite-Check Replay Package

This package reproduces the finite deterministic checks referenced in *Exact Asymmetric TSP in Polynomial Time with High Probability* ([doi:10.5281/zenodo.25404983](https://doi.org/10.5281/zenodo.25404983)).

## Requirements

- POSIX shell (`sh`)
- Python 3.9+ (standard library only; no external packages or network access)

## Run

From this directory, run:

```sh
sh replay.sh
```

The script executes all seven check programs in separate processes and compares each suite's output against its saved `expected.txt`. A passing run ends with:

```text
PASS  all seven check programs matched the reference outputs
```

To verify file integrity before or after running:

```sh
shasum -a 256 -c SHA256SUMS.txt
```

## Suites

| Directory | Finite checks |
|---|---|
| `tworound/` | Two-round exact solver (`17,136` calls on `4,284` matrices against brute force), exact cutoff arithmetic (`107` sizes), phase-one/phase-two checks (`4,174` matrices), anchored conjugation formula (`210` cases), and reverse-price substitution recovery (`1,413` entries across `1,046` paths). |
| `repair/` | One-round baseline solver (`8,568` calls on the same `4,284` matrices). |
| `verify/` | Exhaustive hook-character formula (`434` ordered profile pairs through `n = 7`) and projection identity (`647,773` triples through `n = 6`). |
| `treecheck/` | Rectangular assignment trees (`175` rerootings) and path encodings (`231,160` full assignments). |
| `auditcheck/` | Overlapping-switch conditional moments (`98,784` permutations, `1,282,176` full-vs-projected comparisons), exact inversion checks (`40,320` nine-cycles, `522` regular lists), category-word expansions (`87,376` words), and five negative controls testing invalid early randomization and dropped nonregular enlargements. |

## Scope

These programs verify exact small-instance solver behavior, finite combinatorial identities, and negative controls for invalid conditioning shortcuts. They do not prove the asymptotic probabilistic bounds or the high-probability running-time theorem for continuous random costs, which are proved analytically in the paper.
