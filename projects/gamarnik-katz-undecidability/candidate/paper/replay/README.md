# Python replay

Python 3 standard-library checks for *Empty-start stability of lossless priority networks is undecidable below 90% load*. They are not part of the Lean proof.

```sh
python3 -I -B run_all.py
```

- `run_all.py` runs the two scripts below in sequence.
- `check_counter_pair.py` checks the arithmetic and the gate, detector and selector timing with exact fractions, and simulates single pairs as in the run rule (Lemma 2) under both simultaneous-event rules.
- `check_compiled_network.py` contains a separate compiler from small controllers to priority networks and simulates the networks from the empty state. Its networks are not the output of the Lean function `QueueCircuit.compileNetwork`: they use a fixed tick grid, gate spacing `5*EPS` instead of `10*EPS`, and a different set of stations. It covers a one-register program, a two-register program and a three-register loop under both rules. A one-register run with a shortened detector time, under arrivals-first only, is a negative control and must fail.
