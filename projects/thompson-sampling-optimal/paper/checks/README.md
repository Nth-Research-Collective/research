# Verification package: Ordinary Thompson Sampling Has Bayesian Regret at Most 2d sqrt(T) in Linear Bandits

Nth Research Collective.

## Requirements

- Python 3.10+ (standard library only; no third-party packages).

## Verify and run

From the package folder (the one with `paper.pdf`):

```sh
shasum -a 256 -c SHA256SUMS.txt
sh checks/replay.sh
```

A passing run ends with the script's final pass line. The script runs twice, once in normal mode and once with `-O`.

## Scope

`verify_thompson_linear.py` uses explicit runtime checks (active even under `-O`) and 100% exact rational/integer arithmetic (no floating-point tolerances) to verify finite examples and discrete calculations supporting the manuscript proofs:

1. All 8 one-step posterior outcomes and exact rational drift check ($224 < 225$) of Example 9 (anisotropic 2D instance).
2. A 2D tie-breaking projection check confirming that retaining $A^\star(x,\theta)$ while projecting $\beta = P_{\mathcal{S}}\theta$ preserves the martingale identity and covariance contraction.
3. A 73-node non-isotropic two-context posterior tree with ties confirming the martingale property of $M_t$, covariance contraction, and 146 exact rational fourth-root interval checks of Lemma 14 at $q \in \{1/2, 3/4\}$.
4. Full $\mathbb{F}_q$ field axioms and degree-$\le 2$ polynomial-graph intersection bounds for $q \in \{4, 8, 16, 32\}$ (up to $32{,}768$ vectors).
5. All 4,266 distinct boundary triples certifying the exact integer inequality $384\, n m^2 h \lfloor\log_2 B\rfloor \ge D L_{\mathrm{upper}}$ (hence $n m^2 h \log B \ge \frac{\log 2}{384} D L$) in Lemma 19, including $S = \infty$.
6. Exact $T = 2$ binary enumeration for all $\tau \in \{1, 2, 3\}$ plus full-tree $\mathbb{F}_4$ stopped-supermartingale checks at $H = 1$ ($k = 1$) and $H = 6$ ($k = 2$, exercising 3,951 active steps, 17 early stopping events, and 15 frozen continuation steps).
7. Exact 64-path verification of real-to-sign compression equivalence.
8. Exact rational checks of scalar inequalities used in Sections 2--5.

Universal continuous and asymptotic claims are proved analytically in `paper.tex`.
