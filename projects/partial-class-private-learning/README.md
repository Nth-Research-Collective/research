# Finite Littlestone Dimension Does Not Imply Private Learnability for Partial Concept Classes

## Result

Which partial concept classes can be learned privately? Alon, Hanneke, Holzman and Moran (2021) asked whether finite Littlestone dimension is enough for binary partial classes. Fioravanti, Hanneke, Moran, Schefler and Tsubari (2024), Hanneke, Moran, Schefler and Tsubari (2025) and Blondal, Hatami, Hatami, Lalov and Tretiak (2025) asked related questions about infinite label spaces, private list learning and replicability.

The paper answers all four questions negatively. It builds a countable binary partial class with VC and Littlestone dimension one where the exact minimax error of every (ε,δ)-differentially private learner is 1/2 − mδ/4 for m samples. The same construction gives total classes and list classes with no private learner. It also determines the exact worst-case private risk for every sample size and privacy parameter, and shows that the worst-case VC dimension of a total binary disambiguation of a partial class of Littlestone dimension d on n points is Θ(d log(en/d)).

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25467019](https://doi.org/10.5281/zenodo.25467019)
- All versions: [doi:10.5281/zenodo.25467018](https://doi.org/10.5281/zenodo.25467018)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/partial-class-private-learning/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/partial-class-private-learning/paper/checks/replay.sh
```

A passing run ends with a `PASS` line.

The checks cover finite claims by exact computation. They do not prove the theorems. The paper proves them.
