# The Smallest Greedy Top-Down Decision Tree That ε-Approximates a Monotone Function Has Worst-Case Size exp(Θ(min{n, (log s)^{3/2}}))

## Result

Greedy top-down induction builds a decision tree by always splitting on the most influential variable, or on the split that most reduces an impurity measure such as Gini impurity or entropy. Fiat and Pechyony (2004) and Lee (2009) conjectured that this greedy tree stays close to optimal on monotone targets. Blanc, Lange and Tan (2020) refuted that conjecture, but left a gap: the worst case lay somewhere between exp(Ω̃((log s)^{5/4})) and exp(O((log s)^{3/2})) for a target with an exact decision tree of s leaves.

This paper closes the gap. Under the uniform distribution on {−1,1}^n and for every fixed error ε in (0, 1/2), the worst-case logarithmic size of a greedy tree that ε-approximates a monotone target is Θ(min{n, (log s)^{3/2}}). The lower bound holds for approximate maximum-influence splits, for Gini and entropy splits, for any tie breaking, and for any pruning or leaf labels, with explicit constants. The matching upper bound holds for breadth-first greedy growth and for greedy global-priority growth.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25465111](https://doi.org/10.5281/zenodo.25465111)
- Version 2 retitles the paper to state that the theorem controls the smallest qualifying greedy tree with error at most ε. The mathematics is unchanged.
- All versions: [doi:10.5281/zenodo.25464061](https://doi.org/10.5281/zenodo.25464061)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/greedy-tree-blowup/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/greedy-tree-blowup/paper/checks/replay.sh
```

A passing run ends with `ALL VERIFICATION CHECKS PASSED.` The script runs twice, once in normal mode and once with `-O`.

The checks cover the finite structural invariants and parameter certificates. They do not prove the theorem. The paper proves it.
