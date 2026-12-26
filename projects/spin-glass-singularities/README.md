# The Sherrington-Kirkpatrick free energy is analytic exactly off the zero-field axis and the de Almeida-Thouless line

## Result

The paper studies the limiting free energy F(T, h) of the Ising Sherrington-Kirkpatrick model at temperature T > 0 in a uniform field h. The critical temperature is T = 1.

Results that use no recent preprint (Theorems 1.1 to 1.3):

- For T at least 1, F is real analytic exactly where h is not 0.
- For T > 1, all derivatives in h exist at h = 0, but the Taylor series has radius of convergence zero.
- At every temperature T > 1, the zeros of the partition function in the complex field accumulate at zero field.
- At every temperature and field, the paper identifies the limiting law of the energies needed to flip single spins.

Results that depend on a recent preprint (Theorems 1.4 to 1.6):

- F fails to be analytic exactly on the axis h = 0 and on the de Almeida-Thouless line, and the transition at that line is of third order.
- At fixed field, the entropy and the specific heat are of order T^2 as T tends to 0.
- All configurations whose energy density is close to optimal have a linear pseudogap.

## Limits

- Theorems 1.4 to 1.6 depend on one recent theorem of Lopatto, arXiv:2610.00127: the support of the Parisi measure is an interval, with an atom of mass more than 3/8 at its upper end if it is not a point. That preprint has not been peer reviewed, and its proof was not verified here beyond the finite calculation below. One sentence after Theorem 1.6 also uses Aronow and Lopatto, arXiv:2609.09103, also a preprint.
- The low-temperature results give the order of the quantities, not the constants.
- The program in `paper/checks/` repeats, in exact rational arithmetic, the finite calculation in Appendix A of arXiv:2610.00127. It does not check the written argument that reduces that theorem to those inequalities. No other step of the paper uses a computer.
- No human expert has checked the proofs.
- This paper has no Lean proof and no other formal verification.

This work was produced with material assistance from Beyond, a research system operated by Nth Research Collective. The author, Ian D'Ambrosio, accepts full responsibility for all mathematical claims and proofs. This preprint has not been peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25661864](https://doi.org/10.5281/zenodo.25661864)
- [PDF](paper/paper.pdf) (32 pages) and [LaTeX source](paper/paper.tex)
- [Checks](paper/checks/): what the program verifies

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell, Python 3 and sympy (we used Python 3.12.3 and sympy 1.14.0). From the repository root, run:

```sh
(cd projects/spin-glass-singularities/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/spin-glass-singularities/paper/checks/replay.sh
```

A passing run ends with `all exact comparisons hold`.
