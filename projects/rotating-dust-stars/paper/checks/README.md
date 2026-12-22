# Verification package for *Rotating dust stars do not exist in regular circular spacetimes*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access.

## Replay

From the repository root:

```sh
sh projects/rotating-dust-stars/paper/checks/replay.sh
```

## What the script checks

The script checks the algebra in exact arithmetic. It computes the Einstein tensor of the metric and checks the identities, the equation of motion and the electromagnetic stress. It tests the equations on known exact solutions and rejects deliberately wrong versions of the identities.

The script does not check the analytic steps: the global coordinates, superharmonicity across the axis, the mean value property and the behaviour at horizons and at infinity. The paper proves them.
