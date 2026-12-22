# Checks

`sh checks/replay.sh` runs the Python verifiers in `candidate/paper/replay/`. It needs Python 3.10 or later and the standard library only. A passing run ends with `ALL REPLAY CHECKS PASSED`. The verifiers check finite claims by exact computation. They are described in `candidate/paper/replay/README.md`.

The Lean 4 check is separate. It needs Git and Elan. Run once:

```sh
(cd lean && lake exe cache get)
```

Then run `bash lean/check.sh`. It checks the SHA-256 of `candidate/formal/Challenge.lean` and the Mathlib commit. It builds all modules and checks `example : Challenge.frozen := @Solution.answer`. It accepts only the axioms `propext`, `Classical.choice` and `Quot.sound`.
