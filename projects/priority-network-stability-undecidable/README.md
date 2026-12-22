# Empty-start stability of lossless priority networks is undecidable below 90% load

This folder holds version 1. Version 2 adds a Lean 4 proof and is in [gamarnik-katz-undecidability](../gamarnik-katz-undecidability/).

## Result

Gamarnik and Katz (2009) proved that stability is undecidable for deterministic queueing networks with static buffer priorities, but their construction uses zero service times and finite buffers that lose jobs. They conjectured that undecidability persists when all buffers are infinite and all service times are positive. The conjecture holds for the trajectory that starts from the empty state.

Deciding whether such a network is stable from the empty state is recursively enumerable complete. This holds with strictly positive rational service times, fixed finite routes, static nonpreemptive priorities, period-18 arrivals, and nominal load at most 89/100 at every station. One reduction works under both rules for simultaneous events. The paper also extends the result to mixed-capacity FIFO networks. Stability from every initial state remains open.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25489238](https://doi.org/10.5281/zenodo.25489238)
- All versions: [doi:10.5281/zenodo.25489237](https://doi.org/10.5281/zenodo.25489237)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the scripts verify

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/priority-network-stability-undecidable/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/priority-network-stability-undecidable/paper/checks/replay.sh
```

A passing run ends with the line `ALL REPLAY CHECKS PASSED`. The run takes about one minute.

The checks cover finite claims by exact computation. They do not prove the theorems. The paper proves them.
