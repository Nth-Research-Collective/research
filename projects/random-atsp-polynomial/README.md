# Exact Asymmetric TSP in Polynomial Time with High Probability

## Result

The asymmetric traveling salesman problem asks for the cheapest directed tour through n cities. The paper gives a deterministic algorithm that always returns an optimal tour. When the n(n-1) arc costs are independent and uniform on [0,1], it runs in time n^K with K = 10^58, with probability 1 - o(1).

The best surviving bound was exp(n^(1/2+o(1))), due to Frieze and Sorkin (2007). A quasi-polynomial bound was claimed and then withdrawn in December 2026. The algorithm solves the assignment relaxation, forbids its short cycles, then forbids the short cycles of the new optimum, and lists assignments in order of cost until the first tour appears. The paper also proves that stopping after one round of cuts forces superpolynomial work.

The guarantee holds with high probability, not in expectation. The original Bellmore-Malone expected-time conjecture (1971) remains open. The exponent has no practical meaning.

## Paper and verification

- Publication and permanent archive: [doi:10.5281/zenodo.25404983](https://doi.org/10.5281/zenodo.25404983)
- [Finite-check replay suite](verification/)

## Verify the result

From the repository root, run:

```bash
sh projects/random-atsp-polynomial/verification/replay.sh
```

It needs Python 3.9 or later, standard library only, and no network access. A passing run ends with `PASS  all seven check programs matched the reference outputs`.

The checks cover exact small-instance solver behavior, finite identities, and negative controls. The asymptotic bounds are proved in the paper, not by these programs.
