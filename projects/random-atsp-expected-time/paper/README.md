# Exact Asymmetric TSP in Polynomial Expected Time

Read [the article](main.pdf). Theorem 1 on page 1 separates two claims. The algorithm must return an optimal tour for every input. The expected time bound assumes independent uniform costs on the directed arcs between distinct cities.

Algorithm 1 on page 5 gives the search. Section 3 explains how to count the work after a failed stage. The calculation does not assume independent failures. Section 19 concerns the [earlier search](https://doi.org/10.5281/zenodo.25404983), not Algorithm 1.

## Run the finite checks

From the directory containing `main.tex`, use a POSIX shell and Python 3.12.

```sh
shasum -a 256 -c SHA256SUMS.txt
(cd replay && shasum -a 256 -c SHA256SUMS.txt)
python3.12 -I -B replay/run.py
```

The replay compares 35 checks with 11 saved outputs. The final line must read `PASS all 35 checks matched 11 references`.

The [replay map](REPLAY-MAP.md) lists the calculations and their limits. Some programs test earlier rules. The suite does not implement the entire search or prove an asymptotic bound.

## Build a separate PDF

Keep `algorithm.tex` beside `main.tex`. Run Tectonic from this directory.

```sh
out=$(mktemp -d) && tectonic --keep-logs -o "$out" main.tex
```

The build writes `main.pdf` in the new directory. The file checksum can differ because build metadata can change.
