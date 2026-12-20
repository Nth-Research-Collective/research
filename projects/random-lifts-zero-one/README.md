# Hamiltonicity of Random Lifts Has No Zero–One Law

## Result

A random n-lift of a fixed graph G replaces each vertex by n copies and each edge by an independent uniform perfect matching between the two sets of copies. In 2005, Linial asked whether, for every fixed G, the probability that the lift is Hamiltonian tends to 0 or to 1. Łuczak, Witkowski and Witkowski restated the question as Problem 1.

The answer is no. For an explicit 12-vertex multigraph, the probability converges to a limit p with 161/480 ≤ p ≤ 71/144. The same limit holds for simple bases, for simple bipartite bases, and for bases of arbitrarily high vertex connectivity.

A six-cycle with forced paths reduces the question to a coloring problem on the cycles of three independent random permutations. Frieze's three-permutation theorem completes the argument for the multigraph. A separate directed completion theorem, proved in the paper, gives the simple bases.

Every base in the paper has vertices of degree two or a similar forced bottleneck. Whether a zero–one law holds for bases of minimum degree at least three remains open.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25452831](https://doi.org/10.5281/zenodo.25452831)
- All versions: [doi:10.5281/zenodo.25452830](https://doi.org/10.5281/zenodo.25452830)
- [PDF](paper/main.pdf) and LaTeX source ([main.tex](paper/main.tex), [completion.tex](paper/completion.tex))
- [Finite checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the finite checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/random-lifts-zero-one/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/random-lifts-zero-one/paper/checks/replay.sh
```

A passing run ends with `All finite checks passed.`

The checks cover exact finite identities and exhaustive searches of small lifts. They do not prove the limit. The paper proves it.
