# Verification package for *One-way NFAs require exponentially many states in two-way unambiguous simulation*

Maintained by Nth Research Collective.

## Requirements

- A POSIX shell, `unzip`, and Python 3.10 or newer. The Python verifier uses the standard library only and needs no network access.

## Replay

From the repository root:

```sh
sh projects/two-way-unambiguous-simulation/paper/checks/replay.sh
```

The script extracts `two-way-ambiguity-replay.zip` into a temporary folder and runs `python3 -I -B replay/verify.py` there. A passing run ends with the line `PASS: empty slot, reverse visit, distinct branches, initial final, right-marker final, corrupt suffix`.

## What the archive contains

`two-way-ambiguity-replay.zip` holds the Lean 4 proof, the Python verifier, and the finite run checks. The Lean build (Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) has its own README inside the archive. `Solution.answer` depends only on `propext`, `Classical.choice`, and `Quot.sound`. The Lean source reuses OpenAI's Apache-2.0 diagram library with credit, and the archive keeps the upstream license terms.

The Python checks cover finite identities and examples. They do not prove the theorems. The paper and the Lean proof do.
