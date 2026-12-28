# Answers to six questions of Peres, Schramm and Steif on dynamical percolation on trees

## Result

In 2009 Peres, Schramm and Steif asked six questions about stationary dynamical percolation on trees. The paper answers them in order: No, No, Yes, No, No and Yes. The main results are the answers to Questions 1, 3 and 4.

On a spherically symmetric tree, let w_n be the expected number of vertices at level n connected to the root. If w_n is of order n^2, the times when the root survives have only finitely many components in each bounded interval. If the root survives with positive probability at a fixed time, the bound w_n = O(n log^2 n) alone implies that times with no infinite cluster are dense. Pivotal switches are dense in the boundary of the survival set, yet a first visit after a gap need not be a pivotal switch.

The answer to Question 2 is elementary. The answer to Question 5 uses a tree of unbounded degree and leaves the bounded-degree case open. Part of the answer to Question 6 uses known facts from Peres, Schramm and Steif.

Some site searches and four full texts were not available to us. The literature search was incomplete.

This paper is not peer reviewed. It has no code and no machine-checked proof.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25705652](https://doi.org/10.5281/zenodo.25705652)
- All versions: [doi:10.5281/zenodo.25705651](https://doi.org/10.5281/zenodo.25705651)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))

The `paper/` folder matches the Zenodo archive.

## Check the files

From the repository root, run:

```sh
(cd projects/vacancy/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the proofs.
