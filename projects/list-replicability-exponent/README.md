# Worst-Case Realizable List Replicability Is 2^Θ(d) for Littlestone Dimension d

## Result

A list replicable learner outputs one of a short list of hypotheses, and the list does not depend on the random sample. How short can the list be for a class of Littlestone dimension d? Bun, Livni and Moran (2020), Chase, Moran and Yehudayoff (2023) and Blondal, Hatami, Lalov and Tretiak (2026) studied this question. The best general upper bound was 2^{O(d·min{log d, v*})}, with a log d factor in the exponent.

The paper proves that the worst-case list size over all classes of Littlestone dimension d is between 2^{d−1} and 8d·2^{36d}, uniformly in the accuracy parameter. The worst case is therefore 2^Θ(d), and the log d factor is gone without any assumption on the dual VC dimension. Equivalently, the worst-case global stability parameter is 2^{−Θ(d)}. The same construction gives a deterministic learner with sample complexity 2^{O(d)} ε^{−2} log(2/ε) log(2/δ) and a list that does not depend on the confidence parameter δ. It also covers non-realizable distributions.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25466792](https://doi.org/10.5281/zenodo.25466792)
- All versions: [doi:10.5281/zenodo.25466791](https://doi.org/10.5281/zenodo.25466791)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/list-replicability-exponent/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/list-replicability-exponent/paper/checks/replay.sh
```

A passing run ends with a `PASS` line.

The checks cover finite claims by exact computation. They do not prove the theorems. The paper proves them.
