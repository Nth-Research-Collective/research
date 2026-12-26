# Lean files for "A solution to the Gamarnik-Katz conjectures on the stability of reflected Brownian motion"

The paper is `../paper/paper.pdf`. The folder `Orthant` holds the formal proof of its Theorems 1.1 and 1.2 (Lean 4.32.2, Mathlib v4.32.2).

- `Orthant/Challenge.lean`: all definitions, the four assumed theorems and the full claim `Frozen`. It imports only Mathlib. Read this file first.
- `Orthant/Solution.lean`: the final theorem `answer : Frozen`.
- `Orthant/Check.lean`: checks the type of `answer` and prints the axioms.
- `Orthant/Examples.lean`: small tests of the definitions.

Table 4 of the paper lists where each main step is proved.

## Assumed theorems

They are hypotheses of `answer`, not axioms:

- `BernardElKharroubi`: a fluid path exists from every starting point (1991).
- `TaylorWilliams`: a reflecting Brownian motion exists from every starting point (1993).
- `DupuisWilliams`: global stability of the fluid paths implies positive recurrence (1994).
- `BaeumerKresin`: Proposition 3.2 of arXiv:2612.04766, a map from programs to Turing machines (2026 preprint).

## Check it

    lake exe cache get
    lake build

The build prints `'Orthant.answer' depends on axioms: [propext, Classical.choice, Quot.sound]`.
