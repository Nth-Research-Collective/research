# Empty-start stability of lossless priority networks is undecidable below 90% load

## Result

Gamarnik and Katz (2009) conjectured that stability stays undecidable for priority queueing networks with only infinite buffers and nonzero service times. The paper proves this for networks that start empty.

The stability problem is recursively enumerable complete, even when every arrival stream has period 18 and the nominal load is at most 89/100 at every station.

The theorem is stated in a discrete-tick model and proved in Lean 4. A proof on paper transfers it to the continuous-time model of Gamarnik and Katz. The paper does not treat stability from every initial state.

This paper is not peer reviewed.

## Paper and versions

- Version 3: [PDF](paper.pdf) and LaTeX source ([paper.tex](paper.tex))
- Version 3 is archived at [doi:10.5281/zenodo.25535444](https://doi.org/10.5281/zenodo.25535444).
- Version 2 is archived at [doi:10.5281/zenodo.25511645](https://doi.org/10.5281/zenodo.25511645). Version 1 is archived at [doi:10.5281/zenodo.25489238](https://doi.org/10.5281/zenodo.25489238) and has no Lean proof.
- [Lean 4 source](candidate/formal/), [Python replay](candidate/paper/replay/) and [notes on the checks](checks/README.md)

## Changes from version 2

The main theorem and the Lean files are the same as in version 2.

- Version 3 corrects descriptions of the construction and of the replay.
- Version 2 cited `pair_run_transition` for the run rule without a limit on the run length. With period 18 and service time 1/100, this Lean theorem covers only runs of one or two frames.
- Version 3 omits a remark on Turing machines and the bound O(√(1+t)) on the number of jobs.
- Version 3 omits the appendix on first-in-first-out networks with loss at some classes. The proof of recursive enumerability in that appendix does not cover arrival phases beyond the first period.

## Run the checks

The Python check needs Python 3.10 or later and the standard library only. The Lean check needs Git and Elan. From this folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
sh checks/replay.sh
(cd lean && lake exe cache get)
bash lean/check.sh
```

A passing Python run ends with the line `ALL REPLAY CHECKS PASSED`. The Python replay is not part of the proof. A passing Lean run exits with status 0. `Solution.answer` uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
