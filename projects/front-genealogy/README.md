# What the median reveals about ancestry in branching Brownian motion with selection

## Result

Brunet, Derrida, Mueller and Munier predicted how a jump of the front determines the fraction of descendants of one family in branching Brownian motion that keeps the N rightmost particles. This paper studies the joint law of the front and the ancestry. Start with stationary gaps and observe a fixed interval on the (log N)^3 time scale. The centered median and the ancestral partitions of a fixed uniform terminal sample converge jointly in finite-dimensional distributions. At each jump of height y of the limiting median, each current ancestral block is marked independently with probability 1 - exp(-y). Reading backwards and merging the marked blocks gives the Bolthausen-Sznitman coalescent at time pi^2 t.

For any fixed finite set of times, the median path alone predicts the partition vector as well as the entire unnamed ranked history and sampled ranks.

Blake Stone, and separately Qian Peng and Peiwei Wu, posted manuscripts on the genealogy limit and related front results. The paper treats them as independent and concurrent work and claims no priority for any overlapping result. What it adds is the joint law of the median path and the ancestry, and the statement that the median alone predicts the partition as well as the whole ranked history. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25680886](https://doi.org/10.5281/zenodo.25680886)
- All versions: [doi:10.5281/zenodo.25680885](https://doi.org/10.5281/zenodo.25680885)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/front-genealogy/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
