# The sharp 8/5 ratio for pairwise rules in full-cost randomized list update

## Result

A list algorithm keeps items in order and pays the position of each requested item. Can it do better than ratio 8/5 if it decides how to order each pair from the requests to those two items alone? The paper proves that it cannot. For randomized list update with full access costs, the optimal uniform competitive ratio for pairwise rules is exactly 8/5. The rule can depend on both item names, the initial list, the clock and both items' request times. The proof uses the fact that many prescribed comparisons must fit in one random order.

For unrestricted algorithms, the paper gives a lower bound of 3/2 + 5/17886. A five-item game gives a small surplus that survives expansion to ordinary lists. Both results allow arbitrary paid exchanges and a list-dependent additive constant against an oblivious adversary.

The paper credits Albers, von Stengel and Werchner for the 8/5 guarantee, and cites other recent claims about the unrestricted lower bound as cited in its text. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25700751](https://doi.org/10.5281/zenodo.25700751)
- All versions: [doi:10.5281/zenodo.25700750](https://doi.org/10.5281/zenodo.25700750)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/list-update/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
