# Replay Package: Greedy Top-Down Decision Trees for Monotone Functions

Stdlib-only Python 3 verification suite accompanying the manuscript:

> **The Smallest Greedy Top-Down Decision Tree That $\varepsilon$-Approximates a Monotone Function Has Worst-Case Size $\exp(\Theta(\min\{n,(\log s)^{3/2}\}))$**  
> Ian D'Ambrosio, Nth Research Collective

## Requirements

- Python 3.10 or newer (standard library only; no third-party packages).

## Run

Run in isolated, bytecode-free mode (both standard and `-O` optimized mode, since all checks use explicit `AssertionError` guards rather than bare `assert`):

```bash
python3 -I -B verify_all.py
python3 -O -I -B verify_all.py
```

## What `verify_all.py` Checks

1. **Hypercube potentials (`verify_hypercube_potentials`)**: Exhaustively checks all $256$ Boolean functions ($20$ monotone) on $\{-1,1\}^3$ for the OSSS inequality and O'Donnell-Servedio total-influence bound (using each function's exact DP-computed minimum decision tree size $s_{\min}(g)$ as well as $d=3$, with non-monotone parity as a negative control), the influence-potential drop identity, and the monotone Gini-gain identity.
2. **Impurity gain bounds (`verify_impurity_bounds`)**: Floating-point grid check of $G_{\mathrm{Gini}}(p,u) = u^2$, $G_{\mathrm{ent}}(p,u) \in [u^2/2, 1]$, and strict monotonicity in $u$ across $p \in \{0, 1/200, \dots, 1\}$ and $u \in [0, 2\min\{p,1-p\}]$ including the zero-gain boundary endpoints $p \in \{0,1\}$ and $u=0$.
3. **Toy monotone selector and literal scan tree (`verify_toy_selector_and_tree`)**: Exhaustively builds the literal bounded-scan decision tree for $(h,j,w,k)=(2,1,3,3)$ across all scan caps $0 \le \mathrm{cap} \le 6$ and $(2,2,2,3)$ at $\mathrm{cap} \in \{6, 8\}$, checking exact agreement on all $2^{n_0}$ inputs, no repeated queries, depth $\le \mathrm{cap} + k$, exact monotonicity in every $X$ and $Y$ coordinate, the $2p + 2\rho$ influence cap on $X$-bits under every $Y$-assignment, exact $Y$-bit influence factorization across all $3^6 = 729$ partial $Y$-restrictions, non-constancy under $Y$-restrictions, and a negative control comparing truncated max depth $9$ against untruncated max depth $11$.
4. **Exact rational binomial anti-concentration (`verify_binomial_anticoncentration`)**: Verifies parity, central mass $\ge 1/(4q)$, step ratios $\ge 1 - 4B/q$, and total pivotal probability $\ge c/q$ in exact `fractions.Fraction` arithmetic for $(B,q) \in \{(4,32),(4,64),(8,64)\}$ across all $t < L$ and admissible $z$.
5. **Full-scale parameter certificates (`verify_full_scale_certificates`)**: Verifies the explicit constants $B, c, A$, the theorem witness $(n, s) = (12h^3, 2^{5h^2})$ meeting $m = 5\sqrt{5}\,h^3 = m_0(\varepsilon,\kappa)$, and the sufficient exponent/margin inequalities across five $(\varepsilon, \kappa)$ regimes from $(1/100, 1)$ to $(499/1000, 1/1000)$, together with a full exact rational certificate for $j$ and $M = hj$ (via $\ln 2 = 2\operatorname{arctanh}(1/3)$) and all intermediate bounds at $(\varepsilon, \kappa) = (1/4, 1)$ ($h = 2^{270}, q = 64$).

Note: This script verifies finite structural invariants, exact rational arithmetic, and parameter certificates; the full asymptotic theorem rests on the mathematical proof in the manuscript.
