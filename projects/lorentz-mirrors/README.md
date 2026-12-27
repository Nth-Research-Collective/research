# Infinite trajectories in the dilute Lorentz mirror model in dimensions three and higher

## Result

In the Lorentz mirror model, mirrors sit at random on the sites of a lattice and a ray reflects off each one it meets. In 2025 Elboim, Gloria and Hernández recorded a folklore conjecture: at small positive mirror density, some rays travel forever in dimensions three and higher.

The paper proves this conjecture for independent uniform mirrors on the ordinary cubic lattice. At density p the probability that a given edge belongs to a finite circuit is O_d(p^{1/800}). It also gives lower-tail bounds at scale n^{d-2}/p for cylinder crossings and for distinct infinite trails meeting a cube of side n. The planar question stays open.

The main difficulty is that rays can leave a box and return through ports determined by the same medium. The paper compares short flights with fresh scattering, averaging over starting states. The comparison works for every fixed exterior pairing. It gives enough conducting lines to apply the determinant and flow method of Brisbourne and Grenfell, which the paper uses and credits.

## Limits

- No human expert has checked the proofs.
- This paper has no code and no Lean proof. No part is formalized.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25673691](https://doi.org/10.5281/zenodo.25673691)
- All versions: [doi:10.5281/zenodo.25673690](https://doi.org/10.5281/zenodo.25673690)

## Files

- [PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
