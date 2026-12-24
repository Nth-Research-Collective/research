# Changes

## Version 2 (December 2026)

This list compares version 2 with version 1 (21 December 2026).

Lean:

- `Challenge.lean` now states all 9 lemmas and the existence of the generator of the dilations (`Challenge.lemmaStatements`). The older statements are unchanged.
- Lemma 3.2 is proved with "outside a set of Lebesgue measure zero". The older density statement now follows from it.
- Lemmas 2.1 to 2.5 and 3.3 to 3.5 are proved as the paper states them. Before, some parts were missing or were proved only in special coordinates.
- The collected statements are renamed from `frozen...` to `theoremStatements`, `lemmaStatements` and `remarkStatements`, because some statements were written after their proofs.
- Corollary 1.5(c) is also stated with the distance `d(x, y)` itself.
- The identities and zero statements of Remarks 7.1 and 7.2 and the exact example of Remark 7.3 are proved (`Challenge.remarkStatements`).

Paper:

- Section 8 and Table 1 describe the new coverage.
- The abstract states five consequences with their exact conditions: the closed Lie ball for the heat flow, ferromagnetic couplings and real fields for the pressure, real fields for the decay and for the correlation bound, and zero field for the cumulants. It now names the lemmas in the Lean sentence.
- Remark 7.1, D = 2: the constant factor 4^{-N} binom(2N, N) between the mean and the apolar pairing is added.
- Remark 7.3: a proof that the theorem fails for strong negative couplings, for every D >= 2, replaces a numerical example with D = 4 and J = -2.
- Remark 7.4 is new. A proof for every D >= 2 and J > 0 replaces the computed counterexample to Lemma 3.1 of arXiv:2603.18675.
- Section 1.1: the text no longer says that the decay of longitudinal correlations is new. It follows for real fields from Corollary 1.5(b) and the result of Lees and Taggi. The theorem numbers for Newman's paper are removed, because we could not check them.
- Section 8 names the different route of the Lean proof in Corollary 1.4(a), (b). It no longer says in which order the Lean statements and proofs were written, and Table 1 says "Lean statement" in place of "Frozen statement".
- The email is a plain line under the author name. The footnote is removed.
- Some other sentences are reworded.
- No theorem, corollary, lemma or proof of one is changed.

Script:

- The script `code/verify_lee_yang.py` and Table 2 are removed. The script tested statements on examples. Lean now proves the theorems, corollaries, lemmas and remarks that it tested. The paper proves the counterexample in Remark 7.4 by hand.
- The script in version 1 had errors, which do not affect any theorem. Part 6 divided by the wrong derivative in 300 of its 600 cases, so these cases did not test Lemma 3.5. Table 2 gave two wrong counts: part 7 tested 400 polynomials at three times (not 1200 polynomials), and parts 8 to 10 used 7 fixed graphs in 7 dimensions (not 49 graphs). Parts 3, 11 and 14 had checks that could not fail or that were not made.
