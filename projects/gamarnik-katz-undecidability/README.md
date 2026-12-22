# Empty-start stability of lossless priority networks is undecidable below 90% load

## Result

Gamarnik and Katz (2009) conjectured that stability stays undecidable for priority queueing networks with infinite buffers and positive service times. The conjecture holds for the trajectory that starts from the empty state.

The decision problem is recursively enumerable complete, even with nominal load at most 89/100 at every station. Version 2 checks this theorem end to end in Lean 4. Stability from every initial state remains open. The extension to mixed-capacity FIFO networks is proved on paper only and checked by the Python replay.

This paper is not peer reviewed.

## Paper and versions

- Version 2: [PDF](paper.pdf) and LaTeX source ([paper.tex](paper.tex))
- Version 1 is archived at [doi:10.5281/zenodo.25489238](https://doi.org/10.5281/zenodo.25489238). Version 2 is archived at [doi:10.5281/zenodo.25511645](https://doi.org/10.5281/zenodo.25511645).
- [Lean 4 source](candidate/formal/), [Python replay](candidate/paper/replay/) and [notes on the checks](checks/README.md)

## Run the checks

The Python check needs Python 3.10 or later and the standard library only. The Lean check needs Git and Elan. From this folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
sh checks/replay.sh
(cd lean && lake exe cache get)
bash lean/check.sh
```

A passing Python run ends with the line `ALL REPLAY CHECKS PASSED`. A passing Lean run exits with status 0. `Solution.answer` uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
