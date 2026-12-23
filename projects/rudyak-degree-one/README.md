# Degree-one maps can raise the Lusternik-Schnirelmann category

## Result

Rudyak's conjecture says that a degree-one map M -> N between closed orientable manifolds always satisfies cat M >= cat N. Here cat is the Lusternik-Schnirelmann category. Later papers attribute the conjecture to a paper of Rudyak of 1999, and Rudyak stated it as a question in 2016.

The paper gives closed, simply connected, smooth 19-manifolds M and N and a degree-one map M -> N with cat M = 2 and cat N = 3. So the conjecture is false. N is a principal S^3-bundle over S^16, and M is the connected sum of N with the nontrivial S^17-bundle over S^2. The equality cat N = 3 follows from a theorem of Iwase (2003). The new part is cat M <= 2.

The same example shows that the formula cat(M1 # M2) = max(cat M1, cat M2) fails for closed simply connected manifolds.

The conjecture stays open for normal maps, and the paper has no example with M and N both spin.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25580902](https://doi.org/10.5281/zenodo.25580902)
- All versions: [doi:10.5281/zenodo.25580901](https://doi.org/10.5281/zenodo.25580901)

## Files

- [PDF](rudyak.pdf) and [LaTeX source](rudyak.tex)
- [verify.py](verify.py): checks of the finite claims

## Run the checks

The script needs Python 3.8 or later. It uses the standard library only. From this folder, run:

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
```

A passing run prints 18 lines that start with `ok`, then `all checks passed`, and exits with status 0. It takes less than one second.

## What the checks cover

The proof is by hand. The script checks a homology basis up to total exponent 13, a shuffle identity, a Jacobi identity, the arithmetic in the 10-stem on S^8, and connectivity bounds. Three of these checks (the shuffle identity, the arithmetic and the bounds) only repeat steps from the text with typed-in inputs. The relations in Table 2 of the paper are inputs to the arithmetic check. The paper quotes them from the literature, and the script does not prove them.

The script also computes the E2-term of the unstable Adams spectral sequence in the 10-stem on S^5, S^8 and S^9. This agrees with the key relation. It is evidence at the E2 level only, and the relation eta_8^2 eps_10 = 4 nu_8 sigma_11 is not visible there.
