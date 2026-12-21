# Verification package for *A convex neural code with no open polyhedral realization in any dimension*

Maintained by Nth Research Collective.

## Requirements

- Python 3.10 or newer, standard library only, no network access. All arithmetic is exact rational.

## Replay

From the repository root:

```sh
sh projects/convex-code-no-polyhedral-realization/paper/checks/replay.sh
```

A passing run ends with `PASS: exact predicates, incidence certificate, and four corruption controls`.

## What the scripts check

`generate_code.py` exports the predicate list and incidence certificate. `verify_code.py` does not import the generator. It checks 3,241 labels, 393 ordered incidence steps, 795 incidence pencil records and 144 local box witnesses in exact rational arithmetic. It rejects four corruptions. `verify_incidence.py` and `incidence.py` check the incidence certificate.

The scripts check the finite construction data. They do not prove the theorem. The paper proves the geometric obstruction in every finite dimension.
