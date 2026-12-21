# Verification package for *Empty-start stability of lossless priority networks is undecidable below 90% load*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access. All arithmetic is exact rational. The scripts do not write files.

## Replay

From the repository root:

```sh
sh projects/priority-network-stability-undecidable/paper/checks/replay.sh
```

A passing run ends with `ALL REPLAY CHECKS PASSED`.

## What the scripts check

`check_counter_pair.py` checks the exact affine-cone inequalities, nominal loads, gate and offset-selector truth tables, the empty setup, and the counter-pair runs up to n = 1000 under both simultaneous-event rules. It includes the n = 50, p = 1, q = 3 tie-delay control.

`check_compiled_network.py` compiles fixed-route multiclass static-priority networks with positive rational service times, infinite buffers, period-18 streams and nominal load at most 89/100 at every station. It simulates them from the empty state under both event rules. It covers detector priority at simultaneous arrivals, a single-counter program with a corrupted-transit negative control, and a 2-register, 3-start zero-test protocol.

`check_fifo_extension.py` checks the exact local identities and a 2-register mixed-capacity FIFO simulation from the empty state for Appendix A.

`run_all.py` runs the three scripts in order.

The scripts check finite identities and examples. They do not prove the theorems. The paper proves them.
