# Failure of the energy equality for forced Leray–Hopf solutions of the three-dimensional Navier–Stokes equations

## Result

For a viscous fluid on the three-torus, the kinetic energy at a later time equals the energy at an earlier time, minus the energy lost to viscosity, plus the work done by the force. The question is whether this balance must hold exactly for Leray–Hopf solutions.

The paper shows that it can fail at any fixed positive viscosity when the force is chosen together with the flow. The constructed solution starts from rest, is smooth before an interior time, and loses all its remaining kinetic energy at that time. The local energy defect is a positive point mass. The force lies in L^{2+η}(0,2; H^{-1+η}) for some η > 0 and is singular at the event.

For smooth solutions at the same viscosity, with forces converging strongly in this space, viscous dissipation can concentrate to give exactly this mass.

## Limits

- The force is forced and singular at the event. The result does not address zero forcing or regular forcing.
- The paper does not claim nonuniqueness and does not settle the Millennium problem.
- No human expert has checked the proofs.
- This paper has no code and no Lean proof. No part is formalized.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25673798](https://doi.org/10.5281/zenodo.25673798)
- All versions: [doi:10.5281/zenodo.25673797](https://doi.org/10.5281/zenodo.25673797)

## Files

- [PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
