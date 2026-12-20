# Verification package for *No universal torus hoop bound holds in five spacetime dimensions*

Maintained by Nth Research Collective.

## Requirements

- Python 3.9 or newer (standard library only; no third-party packages, no floating-point arithmetic, no external data files).

## Replay

```bash
bash replay.sh
```

or directly:

```bash
python3 -I check_torus_hoops.py
```

## Scope

`check_torus_hoops.py` executes exact rational and sparse Laurent-polynomial checks for the core algebraic identities and rational inequalities listed below:

1. `topology_and_hopf`: rank-one linking determinant, Hopf map norm and Riemannian submersion identity, Berger volume factor, single Berger sphere latitude-torus upper bound, and the five-dimensional Schwarzschild-Tangherlini Clifford-foliation coefficient $16\pi/3$.
2. `berger`: right-invariant quaternionic frame Lie brackets, Levi-Civita connection coefficients, torsion-free and metric-compatibility identities, sectional curvatures $4-3\tau^2, \tau^2, \tau^2$, and scalar curvature $8-2\tau^2\ge 6$.
3. `conformal`: three-dimensional conformal Christoffel contraction, scalar-curvature identity $R_{v^4\bar h}=v^{-5}(-8\Delta_{\bar h}v+6v)$, pole conformal-factor identity $\cosh x/\cosh(x-c)=(1+e^{2x})/(e^c+e^{-c}e^{2x})$, and stereographic metric identity for $|y|=2e^x$.
4. `slice_curvature`: direct metric two-jet contraction of the slice Ricci and scalar curvature formulas in spatial dimensions $n=2,3,4$ for both Riemannian ($\sigma=+1$) and Lorentzian ($\sigma=-1$) signatures.
5. `collar_and_neck`: neck waist factorization, positive transition curvature lower bound, trace-free Moser collar identities, radial mass derivatives, collar-to-end transition inequalities, and positive scalar-curvature tail $3r_0^3/r^5$.
6. `adm_and_spacetime`: Cartesian ADM flux $3F/r$, ADM coefficient $3\pi/8$, Einstein tensor at $t=0$ in four spatial dimensions, radial and tangential eigenvalues of $q^{-1}P$ on the asymptotically flat ends, and the contracted Bianchi cancellation $\operatorname{div}_q P = \mathrm{d}(\operatorname{tr}_q P)$.
7. `bounds`: horizon volume accounting, tail mass factor $35/12 < 4$, energy coefficient $35\pi/32 < 3\pi/2$, and quantitative counterexample ratios at $\varepsilon=2^{-17}$ ($\beta/E > 2048/3$ and $\beta_{\mathrm{cont}}/E > 1024/3$, both exceeding $16\pi^2/3 > 16\pi/3$).

Global topological, compactness, stability, outermostness, and uniform time-strip arguments are proved analytically in `paper.tex` and are not verified by this script.
