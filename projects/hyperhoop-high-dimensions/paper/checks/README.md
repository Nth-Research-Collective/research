# Verification package for *Hyperhoop Bounds Fail in Dimensions D ≥ 7 and Shortest-Geodesic Horizon Bounds Fail in High Dimensions*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access.

## Replay

From the repository root:

```sh
sh projects/hyperhoop-high-dimensions/paper/checks/replay.sh
```

## What the script checks

`check_horizon_bounds.py` checks the finite claims of the paper by exact rational and symbolic computation. It checks finite claims. It does not prove the theorems. The paper proves them.

## Optional audit

`audit_horizon_bounds.py` is an extra audit. It needs the third-party SymPy package and mixes exact symbolic checks with floating-point sampling. The replay does not run it and does not depend on it.
