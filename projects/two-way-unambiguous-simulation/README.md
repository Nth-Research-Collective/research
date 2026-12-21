# One-way NFAs require exponentially many states in two-way unambiguous simulation

## Result

In the 2025 version of his paper on unambiguity and counters, Yamakami asks whether two-way nondeterministic and two-way unambiguous automata accept the same languages when the input length has no ceiling. They do not. The paper gives an explicit binary language family with one-way NFAs of 6(h+1) states. Each equivalent two-way NFA either has exponentially many states in h, or has at least 2^k distinct accepting runs on w^k for every k at least 1, for one fixed nonempty word w. So no two-way automaton with few accepting runs can simulate the family with few states.

The dichotomy about ordinary runs is proved in Lean 4. The paper reuses OpenAI's order-reversing image method and credits its Apache-2.0 diagram library.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25494751](https://doi.org/10.5281/zenodo.25494751)
- All versions: [doi:10.5281/zenodo.25489774](https://doi.org/10.5281/zenodo.25489774)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the replay verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell, `unzip`, and Python 3.10 or later. The Python verifier uses the standard library only and needs no network access. From the repository root, run:

```sh
(cd projects/two-way-unambiguous-simulation/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/two-way-unambiguous-simulation/paper/checks/replay.sh
```

A passing run ends with the line `PASS: empty slot, reverse visit, distinct branches, initial final, right-marker final, corrupt suffix`.

The Lean build (Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) is in the archive with its own README. The Python checks cover finite examples. The paper and the Lean proof prove the theorems.
