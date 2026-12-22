# Bose–Einstein condensation implies static superfluidity in the Bose–Hubbard model

Ian D'Ambrosio, Nth Research Collective.

## Result

Lieb, Seiringer and Yngvason identified the general relation between Bose–Einstein condensation and superfluidity as unresolved in 2002. The paper proves one implication for the homogeneous grand-canonical Bose–Hubbard model with any positive on-site repulsion: if the condensate density stays positive on periodic boxes, the static transverse stiffness is bounded away from zero uniformly over the allowed wave vectors, including the uniform twist. For hard-core bosons on a torus of side L, the stiffness is at least 2 exp[−8/(n0 − 1/L)] when the condensate density n0 exceeds 1/L.

This paper is not peer reviewed.

## Paper and code

- Publication and permanent archive: [doi:10.5281/zenodo.25542902](https://doi.org/10.5281/zenodo.25542902)
- All versions: [doi:10.5281/zenodo.25518837](https://doi.org/10.5281/zenodo.25518837)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what each script verifies
- [Lean files](lean/) with [statements and replay commands](lean/STATEMENTS.md) and the [clean build log](lean/build-20261222.log)

Lean 4 checks every numbered theorem, proposition and lemma of the paper. [lean/STATEMENTS.md](lean/STATEMENTS.md) lists what it does not check. No human referee has checked the comparison between the Lean statements and the paper.

Version 2 keeps the theorem statements. It replaces the verification account of version 1, adds citations of earlier statements of the implication, adds a remark on the bound with a symmetry-breaking source, states that the constant of Theorem 1 is at most 2e^-32, and supplies two short proof steps.

The `paper/` and `lean/` folders match the version 2 Zenodo archive.

## Run the checks

From the repository root:

```sh
(cd projects/bec-superfluidity/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/bec-superfluidity/paper/checks/replay.sh
```

To build the Lean files:

```sh
cd projects/bec-superfluidity/lean
lake exe cache get
lake build
```

[lean/STATEMENTS.md](lean/STATEMENTS.md) gives the clean-build script that produced the released log.
