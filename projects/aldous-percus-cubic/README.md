# Cubic Scaling and the Exact Leading Coefficient for Near-Optimal Random Matchings

## Result

Take a random matching or assignment problem with independent exponential edge lengths. Ask for the cheapest perfect matching that differs from the optimal one in at least a fraction t of its edges. Aldous and Percus (2003, PNAS) asked how the extra cost per edge grows as t shrinks.

The paper proves that on a typical large instance the extra cost converges to a deterministic convex function E(t) (Theorem A). Letting the graph size go to infinity first and then t to zero, it proves E(t) ∼ κt³ and gives the constant exactly: κ = 2/(9J²), where J is an integral of the unique admissible solution of a four-variable differential system (Theorem B). A certified interval computation gives

0.53283123540 < κ < 0.53283123543.

In the per-vertex normalization of Aldous and Bandyopadhyay (2005), this reads ε(δ) ∼ 4κδ³. Reversing the order of limits gives +∞ at every fixed graph size.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25431799](https://doi.org/10.5281/zenodo.25431799)
- All versions: [doi:10.5281/zenodo.25431798](https://doi.org/10.5281/zenodo.25431798)
- [PDF](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Finite checks](paper/checks/): what each script verifies

The `paper/` folder matches the Zenodo archive, with one exception. `checks/README.md` gives the run command for this repository's layout.

## Run the finite checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/aldous-percus-cubic/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/aldous-percus-cubic/paper/checks/replay.sh
```

The runner executes fourteen scripts and compares each output byte for byte with a saved reference. A passing run ends with `All fourteen verification scripts passed.`

The checks cover exact finite identities, rational constants, and the interval certificate for κ. They do not prove the limit theorems. The paper proves those.
