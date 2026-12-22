# Bose–Einstein condensation implies static superfluidity in the Bose–Hubbard model

Ian D'Ambrosio, Nth Research Collective.

## Result

Lieb, Seiringer and Yngvason identified the general relation between Bose–Einstein condensation and superfluidity as unresolved in 2002. The paper proves one implication for the homogeneous grand-canonical Bose–Hubbard model with any positive on-site repulsion: if the condensate density stays positive on periodic boxes, the static transverse stiffness is bounded away from zero uniformly over the allowed wave vectors, including the uniform twist. For hard-core bosons on a torus of side L, the stiffness is at least 2 exp[−8/(n0 − 1/L)] when the condensate density n0 exceeds 1/L.

This paper is not peer reviewed.

## Paper and code

- Publication and permanent archive: [doi:10.5281/zenodo.25518838](https://doi.org/10.5281/zenodo.25518838)
- All versions: [doi:10.5281/zenodo.25518837](https://doi.org/10.5281/zenodo.25518837)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what each script verifies
- [Lean files](lean/) with [statements and replay commands](lean/STATEMENTS.md)

The Lean files check supporting statements for finite hard-core matrices. Theorems 1 and 2 are not machine checked.

The `paper/` and `lean/` folders match the Zenodo archive.

## Run the checks

From the repository root:

```sh
(cd projects/bec-superfluidity/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/bec-superfluidity/paper/checks/replay.sh
```

For the Lean replay, follow [lean/STATEMENTS.md](lean/STATEMENTS.md).
