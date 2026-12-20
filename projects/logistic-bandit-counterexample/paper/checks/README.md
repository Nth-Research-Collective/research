# Verification package for *A finite logistic bandit refutes a published information-ratio bound and fixes the exact slope exponents*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access. All arithmetic is exact rational.

## Replay

From the repository root:

```sh
sh projects/logistic-bandit-counterexample/paper/checks/replay.sh
```

## What the script checks

The finite witness bounds for the d = 4097 instance, the worked example shells, the explicit proof constants, and the Appendix C variance-ratio certificates at d = 65.

The script checks finite claims. It does not prove the theorems. The paper proves them.
