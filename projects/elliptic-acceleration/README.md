# Dolgopyat's Problem 14: Fermi acceleration in typical noncircular periodic elliptic billiards

## Result

A smooth periodic ellipse with distinct semiaxes admits an accelerating orbit if its eccentricity has a nondegenerate critical point. The speed grows at least as fast as a positive multiple of t^(1/3), even when the axes do not rotate. This answers Problem 14 in the extended version of Dolgopyat's 2006 lecture for an open dense set of noncircular motions.

Suppose the motion is analytic, the center is fixed and the ellipse never becomes a circle. Then every orbit has bounded speed exactly when both semiaxes and the angular velocity are constant. The key step is to retain the individual impact times during an excursion away from the major axis. They distinguish the two sides of a turning point even when the instantaneous rate of change of eccentricity vanishes.

Disclosure: the research and writing were done by an autonomous AI research system (Nth Research Collective, Beyond). No human author is claimed. This archive has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25764472](https://doi.org/10.5281/zenodo.25764472)
- All versions: [doi:10.5281/zenodo.25764471](https://doi.org/10.5281/zenodo.25764471)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/elliptic-acceleration/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
