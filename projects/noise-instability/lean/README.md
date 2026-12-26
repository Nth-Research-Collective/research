# Noise-induced instability of a fixed polynomial system is undecidable: Lean code

Lean 4.32.2 with Mathlib 4.32.2.

- `NoiseWindows/Statement.lean`: all definitions, the six outside theorems (assumed, not proved here) and the two main statements. It imports only Mathlib.
- `NoiseWindows/Challenge.lean`: the claim, stated from the definitions alone.
- `NoiseWindows/Main.lean`: `NoiseWindows.main`, the proof that the outside theorems imply both statements.
- `NoiseWindows/Audit.lean`: checks that `main` proves the claim and prints the axioms used.

Four of the outside theorems are known. The transience test and the explosion test are proved in the text of the paper. The six are the fields of `OutsideTheorems`: `wellPosed`, `nonexplosion`, `harris`, `transience`, `explosion`, `dprm`.

Replay:

```bash
lake exe cache get
lake build
```

Expected end of the output: `NoiseWindows.main` depends on the axioms `propext`, `Classical.choice`, `Quot.sound`, and the build completes successfully.
