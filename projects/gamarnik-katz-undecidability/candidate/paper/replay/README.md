# Exact stdlib replay package

Pure Python 3 standard-library verifiers for *Empty-start stability of lossless priority networks is undecidable below 90% load* (Nth Research Collective). Zero external dependencies.

Run all checks in isolated mode:

```sh
python3 -I -B run_all.py
```

## Files

- `check_counter_pair.py`: exact `Fraction` affine-cone inequalities, nominal loads, gate and offset-selector truth tables, empty setup, and Lemma 1 counter-pair runs up to $n = 1000$ under both simultaneous-event rules (arrivals-first and old-waiters-first), including the $n = 50, p = 1, q = 3$ tie-delay control.
- `check_compiled_network.py`: compiles fixed-route deterministic multiclass static-priority queueing networks (positive rational service times, infinite buffers, acyclic class-to-class routing, period-18 exogenous streams, nominal load $\le 89/100$ at every station) and simulates from the empty state with zero Python control logic under both event rules. Covers detector simultaneous-arrival rank priority, a single-counter program with a corrupted-transit negative control, and a full 2-register 3-start zero-test protocol (`INC`, nonzero `DEC`, zero-branch `DEC`, cross-register switching, and `HALT`).
- `check_fifo_extension.py`: exact `Fraction` local identities and an end-to-end 2-register mixed-capacity FIFO network simulation from the empty state for Appendix A.
- `run_all.py`: executes all three verifiers in sequence.
