# Random Lifts of Regular Graphs Are Hamiltonian

## Result

Take a fixed connected d-regular multigraph G with d ≥ 3 and no loops. Its random n-lift replaces each vertex by n copies and each edge by an independent uniform perfect matching between the two sets of copies. Linial asked in 2005 whether such lifts are Hamiltonian. Łuczak, Witkowski and Witkowski recorded the question as Problem 2 and proved it for bases of minimum degree at least five with an extra condition. The complete graph K₄ is listed as open in Frieze's bibliography of Hamilton cycles in random graphs (Problem 41).

The paper answers yes for every such base. With probability tending to one as n → ∞, the random n-lift has a Hamilton cycle.

It also counts the Hamilton cycles. The count grows like exp(N(log C(d,2) − (d/2)h(2/d))), where N = gn is the number of vertices of the lift and h is binary entropy. The paper gives an asymptotic equivalent for the expected count and the limit law of the count divided by its mean. Only odd short cycles change that limit law.

For directed bases with in- and outdegree two, the answer reverses. Random lifts of the complete bidirected triangle, for example, have no directed Hamilton cycle with probability tending to one. This extends a theorem of Cooper on the union of two random permutations.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25437717](https://doi.org/10.5281/zenodo.25437717)
- All versions: [doi:10.5281/zenodo.25437716](https://doi.org/10.5281/zenodo.25437716)
- [PDF](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Finite checks](paper/checks/): what each script verifies

The `paper/` folder matches the Zenodo archive.

## Run the finite checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/random-lifts-hamilton/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/random-lifts-hamilton/paper/checks/replay.sh
```

The runner executes five scripts and compares each output byte for byte with a saved reference. A passing run ends with `PASS   All five reference outputs matched.`

The checks cover exact finite identities and small exhaustive counts that the proof uses. They do not prove the asymptotic theorems. The paper proves those.
