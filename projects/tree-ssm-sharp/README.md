# Proper Colorings of Trees and High-Girth Graphs Have Strong Spatial Mixing at q = Δ + 1

## Result

Strong spatial mixing means that fixing colors far away changes the color distribution at a vertex by an amount that decays exponentially with distance, even after any other vertices are fixed. In 2023, Chen, Liu, Mani and Moitra proved it for uniform proper q-colorings of trees of maximum degree Δ when q ≥ Δ + 3. They conjectured that it holds down to q = Δ + 1 (their Conjecture 1.2). Below Δ + 1 it fails.

The conjecture is true. For every Δ ≥ 2 and every finite tree of maximum degree at most Δ with color lists of size at least deg(v) + 1, the uniform proper list coloring has exponential strong spatial mixing, with rates that depend only on Δ. The same threshold holds on graphs of maximum degree Δ and large enough girth, with exponential decay of total influence. The graph result extends to weighted antiferromagnetic spin systems, including the Potts antiferromagnet when q ≥ (1 − b)(Δ + 1).

The proof measures distance between distributions with a Fisher metric weighted by −log(1 − x). Under that metric one generation of the tree recursion is a strict contraction. For vertices with at most 61 children, the final inequality is checked in exact rational arithmetic. Larger degrees are proved by hand.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25458830](https://doi.org/10.5281/zenodo.25458830)
- All versions: [doi:10.5281/zenodo.25458829](https://doi.org/10.5281/zenodo.25458829)
- [PDF](paper/main.pdf) and LaTeX source ([main.tex](paper/main.tex))
- [Finite checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the finite checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/tree-ssm-sharp/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/tree-ssm-sharp/paper/checks/replay.sh
```

A passing run ends with `ALL CHECKS PASSED.`

The checks cover the finite certificate and the numerical constants. They do not prove the theorem. The paper proves it.
