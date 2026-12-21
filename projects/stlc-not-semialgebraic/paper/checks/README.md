# Verification package for *Small-time local controllability is not semialgebraic*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access. The scripts do not write files.

## Replay

From the repository root:

```sh
sh projects/stlc-not-semialgebraic/paper/checks/replay.sh
```

A passing run ends with `PASS all finite checks`.

## What the scripts check

`check_control.py` checks exact algebra for the signed moments, state weights, polynomial degrees, angular equations and interpolation. It checks rational resonances with denominator at most 64.

`check_cells.py` checks exact integration of representative finite clock cells: return to the prescribed clock value, continuity across zero imbalance at fixed mesh, and the exit bridge with nonzero velocity. Two negative controls fail as expected: a corrupted first moment does not reset the clock, and a changed initial phase at frequency 1/2 reverses the sign of the orbit-average comparison.

`verify_all.py` runs both scripts.

The scripts check finite identities and examples. They do not prove the theorem, and they do not verify the external cubic stability theorem used in the appendix. The paper proves the theorem.
