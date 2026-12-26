# A solution to the Gamarnik-Katz conjectures on the stability of reflected Brownian motion

## Result

Reflected Brownian motion in an orthant is the standard limit model of a busy queueing network. Its fluid model is the same system without the noise. In 2010 Gamarnik and Katz conjectured that no algorithm decides whether such a process is positive recurrent, and that no algorithm decides whether every path of its fluid model tends to the origin.

The paper proves both conjectures, in every fixed dimension from 1040 on. It also proves that the fluid problem with one given starting point is undecidable in these dimensions. Gamarnik and Katz conjectured in 2010 that this holds in some fixed dimension, and the abstract of their 2015 journal version states it as a result.

The dimensions from 4 to 1039 stay open.

## What the proof assumes

The proof uses four theorems of other authors. The Lean proof has them as hypotheses. Three are published results from 1991 to 1994. The fourth is Proposition 3.2 of Baeumer and Kresin, [arXiv:2612.04766](https://arxiv.org/abs/2612.04766), a preprint of December 2026.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims, proofs and code. This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25646710](https://doi.org/10.5281/zenodo.25646710)

## Files

- [PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)
- [Lean 4 proof](lean/). Read [Challenge.lean](lean/Orthant/Challenge.lean) first: it holds the definitions, the four assumed theorems and the full claim.

## Check the proof

This needs Git and Elan. From this folder, run:

```sh
(cd paper && shasum -a 256 -c SHA256SUMS.txt)
cd lean
lake exe cache get
lake build
```

The build prints the axioms of the final theorem: `propext`, `Classical.choice` and `Quot.sound`.
