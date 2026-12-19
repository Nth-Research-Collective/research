# Exact Asymmetric TSP in Polynomial Expected Time

## Result

The asymmetric traveling salesman problem asks for the cheapest directed tour through n cities. The paper gives a deterministic algorithm that returns a minimum-cost tour on every input with real arc costs. When the n(n-1) arc costs are independent and uniform on [0,1], its expected running time is at most n^C for an absolute constant C. The bound includes all failed searches and the work after the last failure.

In 1971 Bellmore and Malone studied the expected running time of two subtour-elimination algorithms. The paper uses a different algorithm. Whether either of the two Bellmore-Malone algorithms meets this bound under the same distribution remains open.

The paper also shows that the search in the [earlier high-probability paper](../random-atsp-polynomial/) has exponential expected work on the same distribution.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25429324](https://doi.org/10.5281/zenodo.25429324) (version 2)
- All versions: [doi:10.5281/zenodo.25428318](https://doi.org/10.5281/zenodo.25428318)
- [PDF](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Replay map](paper/REPLAY-MAP.md): the finite calculations and their limits

The `paper/` folder matches the Zenodo archive, with one exception. `REPLAY-MAP.md` omits a final paragraph about a command outside the package, and `SHA256SUMS.txt` lists its new checksum.

## Run the finite checks

The checks need a POSIX shell and Python 3.12. They use the standard library only and no network access. From the repository root, run:

```sh
cd projects/random-atsp-expected-time/paper
shasum -a 256 -c SHA256SUMS.txt
(cd replay && shasum -a 256 -c SHA256SUMS.txt)
python3.12 -I -B replay/run.py
```

The replay compares 35 checks with 11 saved outputs. A passing run ends with `PASS all 35 checks matched 11 references`.

The checks cover finite examples. They do not run the full algorithm, and they do not prove the asymptotic bounds. The paper proves those bounds.
