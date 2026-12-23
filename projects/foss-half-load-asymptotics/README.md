# At two-server half load, a cx⁻² service tail gives a 3c²x⁻² log x waiting-time tail

## Result

Foss asked in 2009 for an exact stationary waiting-time tail in a first-come, first-served queue with two servers at half load. In such a queue with unit mean interarrival gaps, unit mean service times, service tail cx⁻²(1+o(1)) and a lighter gap tail, P(D > x) ∼ 3c²x⁻² log x.

The paper also derives exact waiting-time tail equivalents for every fixed server count s ≥ 1, every stable offered load ρ in (0, s), and every regularly varying service tail of index −α with α > 1. At integer loads it assumes a lighter gap tail. The single-server case is classical (Pakes, Veraverbeke) and the noninteger-load two-server cases are known (Foss and Korshunov).

## Scope

- The answer to the half-load question holds under a condition that Foss does not impose: the gap tail is lighter than the service tail.
- The paper claims no priority for answering the question of Foss.
- It claims no priority for the single-server case, the noninteger two-server cases, or the two-server, integer-load-1, pure-power case with 1 < α < 2.
- At noninteger load with s ≥ 3, Foss and Korshunov (2012) remarked that such an equivalent seems to be correct. The paper adds its proof and the constants.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25571699](https://doi.org/10.5281/zenodo.25571699)
- All versions: [doi:10.5281/zenodo.25571698](https://doi.org/10.5281/zenodo.25571698)
- [PDF](paper/main.pdf) and LaTeX source ([main.tex](paper/main.tex)). Compile with `tectonic main.tex`.
- [Lean 4 project](lean/): the full main theorem, with witnesses that its hypotheses can hold together
- [Finite checks](replay/): standard-library Python

## Run the checks

The finite checks need Python 3.9 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/foss-half-load-asymptotics/replay && python3 -I -B verify.py)
```

A passing run ends with `PASS: all finite controls`. These checks test finite path comparisons, forcing blocks, fluid examples and coefficient identities. They do not prove the asymptotic limits.

To check the formalization (Lean 4.32.2 and Mathlib), run:

```sh
(cd projects/foss-half-load-asymptotics/lean && lake exe cache get && lake build Challenge Verify InputWitness)
```

`Verify` checks that `Solution.answer` has type `Challenge.frozen` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean, the delay is the empty-past supremum. Uniqueness among causal stationary laws is proved in the paper and is not part of the formal statement. The critical limit process is indexed by rational times in [0, 1].

## Disclosure

Beyond, a research system operated by Nth Research Collective, assisted in developing and checking the proof, formalizing it in Lean 4, and preparing the paper and checks.
