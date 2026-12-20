# The Sharp Separator Constant in Simon's Inequality for the Potts and Random-Cluster Models Is q^(k−1)/k for Every Real q > 2

## Result

Simon's inequality bounds the Ising correlation between two points by a sum over a vertex set that separates them. Grimmett's 2014 Open Problem 4 asks whether the same inequality holds for the random-cluster and Potts models with a constant that depends only on q.

For every real q > 2 and every separator of k vertices, the least universal constant is exactly q^(k−1)/k. No finite constant that depends only on q suffices, and the coefficient-one extension of Simon's inequality fails for every q > 2 and k ≥ 2. The sharpness persists on finite bipartite graphs of arbitrarily large girth, and with maximum degree three. When one correlation is restricted to a subgraph on one side of the separator, the sharp constant is max{q^(k−1)/k, q^(k−2)}. At q = 2 both constants equal 1.

Two explicit finite counterexamples to coefficient 1 are machine-checked in Lean 4: the four-cycle at q = 9 with ratio 12788/12769, and a 4,804-vertex graph at q = 3. For 1 ≤ q ≤ 2 the paper also proves coefficient 1 when one side is a tree of two-terminal networks.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25466801](https://doi.org/10.5281/zenodo.25466801)
- All versions: [doi:10.5281/zenodo.25466800](https://doi.org/10.5281/zenodo.25466800)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies, and the standalone Lean 4 project in [checks/lean](paper/checks/lean/)

The `paper/` folder matches the Zenodo archive.

## Run the checks

The Python checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/potts-separator-sharp/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/potts-separator-sharp/paper/checks/replay.sh
```

A passing run ends with a `PASS` line.

The optional Lean 4 check needs `elan` and `lake`. See [checks/README.md](paper/checks/README.md).

The checks cover finite claims. They do not prove the general theorems. The paper proves them.
