# Noise-induced instability of a fixed polynomial system is undecidable

## Result

Additive noise can destroy the stability of a globally stable system. Scheutzow gave a planar example in 1993. The paper shows that no algorithm can predict this from the strength of the noise, even for one fixed system.

It constructs one polynomial vector field b with rational coefficients, whose origin is globally asymptotically stable. For every integer n ≥ 1, the equation dS = b(S) dt + (1/n) dB, with B a standard Brownian motion, either converges exponentially fast to a unique equilibrium law, or tends to infinity almost surely from every starting point. No algorithm decides from n which of the two happens. For a second fixed polynomial field, no algorithm decides from n between exponential convergence and explosion in finite time with positive probability. The behaviour at 1/n holds for all noise strengths within 1/(1000 n²) of 1/n.

We found no earlier statement of this result for stochastic differential equations. Douglas and Mghirbi proved a result of the same form for cellular automata in November 2026.

## What the proof assumes

The Lean proof takes six theorems as named hypotheses: `WellPosed`, `NonexplosionTest`, `HarrisTheorem`, `TransienceTest`, `ExplosionTest` and `DPRM`. Four of them are standard. The paper proves the other two, the transience test and the explosion test, in its text (Section 8). Those two proofs are not formalized in Lean. No human expert has checked the proof. Khasminskii's book, which the paper cites, was not opened.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims, proofs and code. This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25649241](https://doi.org/10.5281/zenodo.25649241)

## Files

- [PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)
- [Lean 4 code](lean/). Read [Statement.lean](lean/NoiseWindows/Statement.lean) first: it holds the definitions, the six assumed theorems and the two main statements. [Challenge.lean](lean/NoiseWindows/Challenge.lean) states the claim from those definitions alone.

## Check the proof

This needs Git and Elan. From this folder, run:

```sh
(cd paper && shasum -a 256 -c SHA256SUMS.txt)
cd lean
lake exe cache get
lake build
```

The build prints the axioms of the final theorem: `propext`, `Classical.choice` and `Quot.sound`.
