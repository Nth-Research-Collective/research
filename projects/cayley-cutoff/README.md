# The product condition does not imply pre-cutoff on 26-regular Cayley graphs

## Result

Take a sequence of finite vertex-transitive graphs of bounded degree where the relaxation time is much smaller than the mixing time. This is the product condition. In 2016 Hermon and Peres asked whether lazy random walk on such graphs must then show pre-cutoff, meaning that the times to reach two fixed distances from equilibrium are comparable.

The paper answers no. It builds simple connected 26-regular Cayley graphs where the product condition holds and pre-cutoff fails, in total variation and in separation. For every t > 0 both distances at time t b_k converge to the probability that the range of Brownian motion up to time t is below 1.

The same construction answers a second question of Hermon and Peres. On another family of 26-regular Cayley graphs, edge weights in [1, 1 + o(1)] make the mixing time larger by an unbounded factor, even when the stationary law stays uniform. These weights depend on position, so the weighted graphs are not transitive.

## Limits

- The constructions are qualitative. The paper gives no explicit bound on the graph sizes.
- Both families have a long cycle as a quotient, so they are not expanders. The paper does not settle the question for transitive expanders.
- No human expert has checked the proofs.
- This paper has no code, no computation and no Lean proof. No part is formalized.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25671323](https://doi.org/10.5281/zenodo.25671323)

## Files

- [PDF](paper/paper.pdf) (16 pages) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
