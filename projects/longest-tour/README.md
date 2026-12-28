# Maximum TSP in the Euclidean plane is strongly NP-hard

## Result

In 1999 Fekete asked how hard it is to find a longest tour of points in the Euclidean plane. Hardness in dimension three and higher was known (Fekete, and Barvinok, Fekete, Johnson, Tamir, Woeginger and Woodroofe, 2003). This paper proves strong NP-hardness in the plane, even for distinct integer points with polynomially bounded coordinates. The same proof applies to longest Hamiltonian paths with prescribed or free endpoints.

The proof represents each vertex of a grid graph by a disk. Every pair of disks intersects, but only grid neighbors touch externally. This gives a sharp upper bound on tour length whose gap survives rounding the centers to integer points after scaling.

Some literature sources could not be opened. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

Version 3 corrects the title block, removes a redundant table and box from Section 2, and names the source of a cited lemma. No step of the proof changed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25723710](https://doi.org/10.5281/zenodo.25723710)
- Version 1: [doi:10.5281/zenodo.25706936](https://doi.org/10.5281/zenodo.25706936)
- Version 2: [doi:10.5281/zenodo.25722521](https://doi.org/10.5281/zenodo.25722521)
- All versions: [doi:10.5281/zenodo.25706935](https://doi.org/10.5281/zenodo.25706935)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/longest-tour/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
