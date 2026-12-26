# Temperature chaos holds for every mixed even p-spin Ising spin glass

## Result

Take the mixed p-spin Ising spin glass with Gaussian disorder and any exponentially summable mixture of even interactions. Examples are the Sherrington-Kirkpatrick model and a pure p-spin model with p even. Fix two different temperatures, use the same disorder for both, and sample one configuration from each Gibbs measure.

The paper proves that at zero external field the overlap of the two configurations tends to zero. It exceeds any fixed epsilon > 0 in absolute value with probability at most C exp(-N/C), where N is the number of spins. With deterministic fields the overlap concentrates at an explicit constant at the same rate.

This property is called temperature chaos. Panchenko proved it in 2016 for generic mixtures, which excludes all finite ones. Aronow and Lopatto proved it in 2026 at zero field under a condition on the two Parisi measures, which covers the Sherrington-Kirkpatrick model. The paper also covers changes of the mixture, of the field and of the correlation between the two disorders. The convergence, without a rate, extends to independent couplings with the same means and covariances whose law depends only on the order of the interaction.

The proof has the same outline as the one in Section 9 of Aronow and Lopatto, and the comparison in Section 3 is close to theirs. The paper says where the arguments differ.

## Limits

- The paper treats even interactions at fixed parameters. It gives no explicit constant C and does not treat random fields or temperatures that merge as N grows.
- No human expert has checked the proofs.
- This paper has no code, no computation and no Lean proof. No part is formalized.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25662251](https://doi.org/10.5281/zenodo.25662251)

## Files

- [PDF](paper/paper.pdf) (20 pages) and [LaTeX source](paper/paper.tex)
- [SHA256SUMS.txt](paper/SHA256SUMS.txt)

## Check the files

From the `paper` folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
```
