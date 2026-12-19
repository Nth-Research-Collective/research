# Cubic scaling and the exact leading coefficient for near-optimal random matchings: finite checks

These fourteen deterministic Python scripts verify exact finite-size identities, rational constant arithmetic, counterexamples, concentration bounds, samplewise rounding bounds, the interval-arithmetic ODE certificate for $\kappa$, and the exact PNAS Table 1 consistency checks used in `../main.tex`. All asymptotic convergence statements are proved analytically in the manuscript.

## Replay

Run from the repository root:

```sh
sh projects/aldous-percus-cubic/paper/checks/replay.sh
```

The suite requires Python 3.10+ (standard library only), a POSIX shell, `mktemp`, and `diff`. The runner executes every script in isolated mode (`python3 -I`) with assertions enabled (`__debug__`), compares each output byte for byte against `reference/<name>.txt`, and exits nonzero on the first mismatch.

## Exact-coefficient and PNAS comparison checks (Section 14)

| Script | Result | What is checked |
|---|---|---|
| `certify.py` | Theorem B, Section 14.1 | Enforces the step bounds of Section 14.1 and evaluates the two trial initial values $b_-=0.73232280479010$ and $b_+=0.73232280479013$ on $[0, 13/2]$ using 832 steps of size $1/128$, degree-46 Taylor polynomials, and directed integer-interval arithmetic at precision $2^{-192}$ with rigorous Taylor remainders $9(19/128)^{47}$. Verifies $k>0$ throughout, $k_-'(13/2)<0$, $k_+(13/2)>1$, $0.64580128545848 < J < 0.64580128546832$, $0.53283123540 < \kappa < 0.53283123543$, and $2.13132494160 < 4\kappa < 2.13132494172$. |
| `table.py` | Section 14.2 | Uses exact fractions to test all ten MM rows from Table 1 of Aldous and Percus (2003, PNAS 100:11213, DOI 10.1073/pnas.1635191100): single-price violations allowing $\pm 0.0005$ in $d,e$ and $\pm 0.005$ in $\lambda$, incompatible unit-rescaling bounds ($r\ge 7/25$ vs $r\le 33/130$), cumulative slope bounds ($0.01912 \le e_{10} \le 0.02592$), through-origin cubic least-squares comparison ($2.30623 < a_{\text{printed}} < 2.30624$ vs $0.46437 < a_{\text{compat}} < 0.68396$), and one-step sign check. |

## Typical-instance checks (Sections 10–11)

| Script | Result | What is checked |
|---|---|---|
| `concentration_checks.py` | Lemmas 12–13 | Single-coordinate support, bounded variation, and conditional variance after averaging over the future on small discrete product laws with a large absent atom (43,278 coordinate comparisons and 1,854 variance tests). |
| `cycle_witness.py` | Lemma 15, (38) | Constructs the rotated prefix and deletes its next old edge in 1,343 interpolations (including 690 empty prefixes) on 240 graphs, checking optimal-edge count, weight bound, absence of conflicts, and completion feasibility. |
| `verify_rounding.py` | Lemma 15, (36)–(37) | Computes the samplewise dual two ways (line intersections and lower convex hull), enumerates the exact one-deletion completion cost on 34,117 arrays ($K_{2,2}, K_4, K_{3,3}, K_6$ exhaustively plus 27 larger cases with cycle ties), and compares hard right-endpoint values to dual left-endpoint values across 101,586 grid intervals. |

## Finite-size, second-best, and expected-overlap checks (Sections 2–9, 15)

| Script | Statements in the manuscript | What is verified |
|---|---|---|
| `constants.py` | Sections 4–9 | Exact rational verification of all fixed constants ($c=2^{-67}$, $C_+$, $4c$, $4C_+$, collision, simplex, reservoir, and completion constants). |
| `assignment_checks.py` | Section 2, Section 4 (`e:slack`, `e:count`) | Dual-tree reconstruction ($n=2..7$, 568 matrices, 50,352 assignments), slack and ancestor containment (76,600 cycles), unordered chord-count inequality ($n=2..5$, 64,304 subsets). |
| `tree_checks.py` | Section 2 (`e:q`), Lemma 3 | Tree coordinate Jacobian ($n=2..4$, 75 pairs), weighted tree law (6 profiles, 574 maps), terminal contraction and likelihood over 1,396 transcripts (5,420 root tests). |
| `partial_map.py` | Section 2, Lemma 3 | Explicit $n=2$ orientation/shift checks, separate-$q_j$ mixture control ($6/7$ vs $3/4$), exact conditional-root enumeration through $n=4$ (2,710 root tests). |
| `path_checks.py` | Section 5 (Lemma 5), Section 6 (Lemma 6) | Directed cut/DFS cycle switches (144 cases, 30,790 moved rows) and two-forest augmentations on $K_{N,N}$ and $K_N$ (72 completions, 866 augmentations). |
| `second_best_check.py` | Section 6.1 (Remark on second-best gap) | Exact $3\times 3$ spanning-tree counterexample ($C=[[100,350,350],[200,150,141],[300,560,240]]$) confirming optimum $490$, least nonbasic chord slack $1$, and second-best gap $300$ (lexicographic excesses $(0,311,300,301,620,310)$). |
| `limit_checks.py` | Section 7 (`e:rec`), Proposition 11 | Exact vertex-deletion Gibbs recursion and finite primal/dual comparison on $K_{3,3}, K_{4,4}, K_4, K_6$. |
| `two_stage_checks.py` | Section 7 (`e:master`), Section 8 (`e:lip`, `e:transfer`), Section 15 | Exact rational $K_6$ depth-2 mass violation ($3067726/831215 > 3$) and $K_{3,3}$ vs $K_6$ marked-increment gap ($3/82$ at $\lambda=1/5$). |
| `continuous_dual.py` | Proposition 11, Theorem 2, Section 15 | Exact continuous exponential gap tails and duality on $K_{2,2}$ ($\mathbb{E}G=3/2$) and $K_4$ ($\mathbb{E}G=31/18$). |
