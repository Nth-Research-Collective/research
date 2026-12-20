# Verification package for *Predetermined-step stochastic gradient descent has exact last-iterate exponent*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access.

## Replay

From the repository root:

```sh
sh projects/sgd-last-iterate-exponent/paper/checks/replay.sh
```

A passing run ends with `ALL 6 VERIFICATION CHECKS PASSED.`

## What the script checks

1. Exact rational polynomial identities for the composition lemmas and the three-regime exponent junctions.
2. Rational inequalities for the composition-tree parameters.
3. A numerical sweep of the implicit root in the local lemma.
4. An exact-expectation check of the join lemma over all 64 noise realizations on a two-dimensional smooth convex objective.
5. A gradient-descent simulation of the transfer lemma on a signed schedule.
6. Finite checks of the step-selection proposition and the Huber lower-bound lemma.

The script checks finite and numerical claims. It does not prove the theorem. The paper proves it.
