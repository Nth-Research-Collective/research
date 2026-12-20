# Reproducible Finite Checks for *Rainbow Hamilton Cycles at the Hitting Time*

Run all ten finite checks using a POSIX shell and Python 3.9+ (no external packages or network access required). From the repository root:

```sh
sh projects/rainbow-hamilton-hitting/paper/checks/replay.sh
```

Each script runs under `python3 -I` (with assertions enabled) and is compared verbatim against its reference output in `reference/`.

## Map to Paper Statements

- `core.py` -> Lemmas 3, 6, 14: exact rational verification of Poisson/hypergeometric lower-tail rates and the constant $C_{\mathrm{star}} = 1.024 \times 10^{21}$.
- `reverse.py` -> Lemma 5: exact mark-completion counts and survival moments ($n = 2, 3, 4$).
- `local.py` -> Lemmas 4, 6: single-vertex replacement identity across all $256$ subgraphs of the $2$-cube ($6144$ tests) and candidate-count checks.
- `join.py` -> Lemmas 8, 9: exact first-return integral across all $8$-letter relative cycle types and determinant/moment checks on a multihypergraph.
- `partial.py` -> Lemma 10: exhaustive $6$-letter projection, parity, agreement-gain, and joint-count identities with two distinguished labels.
- `stopping.py` -> Lemmas 11, 12, 13: $K_4$ clipped stopping-time comparison (counting advances and exceptional-mark corrections) and two-color averaging across all $K_4$ patterns.
- `paths.py` -> Lemma 15: $13$ acyclic center neighborhoods ($1378$ orientations, $4710$ reversed early arcs, $2$-incidence loss check).
- `residual.py` -> Sections 6.1 and 6.2: exact conditional residual floor equivalence ($n = 4, q = 5$) with early and late forced edges, and traversal-count identity.
- `stress_tests.py` -> Sections 2, 4--6: ordered-draw residual conditional uniformity ($36$ supports $\times$ $24$ orders), two distinct negative controls (forbidding loops retains $4/36$; forbidding shared ordered coordinate pairs retains $2/36$, disjoint), partial-identification projection controls, explicit $K_4$ exceptional-mark witness, explicit $K_5 \setminus \{1,3\}$ two-color averaging, and strict exact rational (`Fraction`) exponent bounds.
- `adaptive_and_k4.py` -> Sections 1, 2, 6: exact adaptive-exposure conditional uniformity across $28{,}056$ records ($60{,}480$ record--support pairs for $q \in \{4,5\}$, $f \in \{1,2\}$), exact $K_4$ stopped-process enumeration across all $720 \times 203$ order-pattern pairs ($q \in \{4, 5, 6, 10^{20}\}$), and strict rational bounds.

These finite checks verify algebraic identities, conditioning symmetries, and rational inequalities used in the proof. The asymptotic theorems in the paper are proved analytically.
