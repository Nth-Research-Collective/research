# Linear variance and point masses for longest common subsequences of two iid words with the same finite law

## Result

For two independent words of length n with iid letters of any common nondegenerate finite law, the longest common subsequence length has variance of order n and largest point mass of order n^(-1/2). The same holds for unit edit distance. Deng recently claimed linear variance for fair binary words. This paper extends his method to general common laws, and bounds the probability of every interval of width w by C(1 + w)/sqrt(n).

Xu's results on the boundary of the length range are separate and are not claimed here. The case of different letter laws remains open. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25706962](https://doi.org/10.5281/zenodo.25706962)
- All versions: [doi:10.5281/zenodo.25706961](https://doi.org/10.5281/zenodo.25706961)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/random-alignment/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
