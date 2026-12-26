# Check of Appendix A of arXiv:2610.00127

The paper uses one imported theorem, marked (S): the support of the Parisi measure is an interval (P. Lopatto, arXiv:2610.00127, a preprint that has not been peer reviewed). Theorems 1.4 to 1.6 of the paper depend on it.

The proof of that theorem contains a finite exact calculation in its Appendix A: three polynomials with rational coefficients are positive, which is reduced there to inequalities between rational numbers (89 bounds for Bernstein coefficients and four bounds at two single points).

`lopatto_appendix_a.py` builds the polynomials from their definitions, solves for the multipliers instead of copying them, and checks these inequalities and the signs used with them in exact rational arithmetic. It stops with an error if one of them fails.

It does not check the written argument that reduces the theorem to these inequalities. No other step of the paper uses a computer. The check does not prove any theorem of the paper.

## Run

    sh replay.sh

It needs a POSIX shell, Python 3 and sympy (we used Python 3.12.3 and sympy 1.14.0). It takes about one second. The last line of the output is `all exact comparisons hold`.
