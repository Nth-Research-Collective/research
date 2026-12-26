# The exponents 3/2 and 5/2 for endpoint probabilities and polygon numbers of self-avoiding walks on the honeycomb lattice

## Result

In 1982 Nienhuis predicted the critical exponents of the planar O(n) model, which for n = 0 describes self-avoiding walks and polygons. The paper proves two laws that these predictions suggest, on the honeycomb lattice and at every length.

- The most likely endpoint of a uniform n-step self-avoiding walk has probability n^(-3/2+o(1)) as n tends to infinity through all integers.
- The number of n-step self-avoiding polygons, counted up to translation, is (2+√2)^(n/2) n^(-5/2+o(1)) as n tends to infinity through the even integers.

## Limits

- Both theorems assume estimates for bridges, arches and walks from three OpenAI preprints of September 2026. One of them uses three more preprints of the same series. These preprints are not peer reviewed, and the proofs in them were not verified here. The paper states which conclusion uses which estimate.
- A known gap in the proof of one cited estimate, and the proposed repair, are discussed in the paper (Remark 7.2).
- The distance law n^(3/4+o(1)) for the two ends of the walk follows from the first theorem and a diameter bound. It was posted by Zhang on 17 December 2026. It is not a result of this paper.
- For polygons, earlier results gave the exponent of the tail sums. The paper controls single coefficients at every large even length.
- No human expert has checked the proof.
- This paper has no Lean proof and no other formal verification.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25650102](https://doi.org/10.5281/zenodo.25650102)

## Files

- [PDF](paper/paper.pdf) (24 pages) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
