# Counting syzygies with a lightest body in the middle in the Newtonian three-body problem

## Result

Three bodies attract each other by Newtonian gravity. A syzygy is the moment when they lie on one line. Choose a body of minimum mass. At zero angular momentum and any fixed negative energy, any finite number of alignments can occur between equilateral triple collisions, with that body in the middle every time. This answers Montgomery's 2007 counting question.

On complete collision-free orbits, every finite run of the chosen letter occurs, but an infinite run is impossible even in one direction. The set of itineraries is nonclosed for every mass triple. A run lasts a bounded physical time, and its length forces exponentially small size at one end. The paper gives the sharp exponent and the limiting ratios of successive sizes and time intervals.

For release from rest, the paper computes the exponential decay rate of the area of initial shapes that give at least n such letters first. It also shows that the equilateral motion has the uniquely shortest lifetime, separated by a positive gap from all others.

Earlier work is credited as cited in the paper. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25695483](https://doi.org/10.5281/zenodo.25695483)
- All versions: [doi:10.5281/zenodo.25695482](https://doi.org/10.5281/zenodo.25695482)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/syzygy-count/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
