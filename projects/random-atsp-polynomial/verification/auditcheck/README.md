# Exact finite checks for overlapping trial permutations

Run from this directory with a standard Python 3.9+ interpreter and assertions enabled.

```sh
python3 check_overlap.py
```

There are no inputs, external packages or random samples. Each printed probability is a ratio of counts. The program ran in about four seconds in the preparation environment. A failed identity raises an exception.

## What the test counts

The manuscript writes a trial as a product of the base permutation Q with a permutation acting on the right. Labels here begin at zero. A short observation is a colored directed cycle of length one or two, with at least one switched step. A switched step at x uses Q(f(x)) and a straight step uses Q(x). The tests use every compatible color pattern, even when no candidate would use it.

The five cases in `CASES` fix a cycle type, two trials, and a list of required observations. Each pair defines its partial injection f, with any extra rows supplied in the case. B means that the list occurs, allowing additional observations. C means that the list is complete. Each printed vector gives the number of base permutations, first-trial successes, second-trial successes and joint successes in that order.

The program exhausts the B sample spaces. For a single base cycle, it contracts prescribed paths and enumerates every cyclic order of the resulting paths. For two equal cycles, it enumerates all permutations of the type and filters. It checks the cardinalities by a separate factorial count. The five case counts sum to 98,784. The following tests concern exact identities.

1. Split each trial at private intervals after protecting every endpoint of the prescribed arrows. The predecessor of each remaining interval becomes a marker. Check the factorization, the fixed points of the outside factor, and commutation with the other trial. Keep even singleton private intervals in this finite test.
2. Enumerate all permutations of the unprotected private points. Compare the tour test on the full product with the tour test after projecting onto the private points and markers, rejecting products with a missed cycle. This makes 1,282,176 comparisons.
3. On B the separate conjugator averages and their product must give the direct first and mixed moments. Compute the exact C counts separately and recover them from alternating binomial moments of the additional observations.
4. In a separate pass over all 40,320 permutations of the nine-cycle type, take every sublist of every observation. Count completions of its prescribed arrows, test the forced-cycle criterion for regular lists, and invert the sums for all four weights. This covers 4,746 exact observations and 4,934 distinct prescribed lists, including overlaps. This pass overlaps the first case and is kept separate from its total.
5. Independently expand all 87,376 ordered words of lengths one through seven for four rational choices of the two private, shared and untouched proportions. Check the finite coefficients used in the overlap and missed-cycle series. These are formal category counts with replacement. They are not exact predictions for finite permutations.

## Negative controls

A second calculation deliberately imposes the exact event C before randomizing the private intervals. This replaces the conditional law by one that generally lacks the required conjugation symmetry. All five examples give different joint moments. For example the first uses a uniform nine-cycle, trials (0 1 2 3 4) and (0 1 2 5 6), and a prescribed switched loop at 7. The partial injection sends 0, 1, 3, 4, 5, 7, 8 respectively to 1, 2, 4, 0, 6, 8, 7. The actual C joint probability is 532/985. The invalid randomization gives 56/197. On B both calculations give 742/5040.

Deliberately omitting nonregular enlargements during finite inversion gives a wrong joint count in 30 of the 522 regular prescribed lists in the separate nine-cycle pass. The proof must control their contribution after weighting and taking the limit.

## Scope

These tests verify finite algebra, exact counting and the order of the conditioning operations on the specified examples. They do not prove uniform asymptotic error estimates, existence of the required large trial families, the character estimates, a running-time bound, or the random ATSP theorem. The negative controls test shortcuts that the proof must avoid.
