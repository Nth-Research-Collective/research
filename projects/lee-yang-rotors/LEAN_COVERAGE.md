# Lean coverage

The statements are in `lean/LeeYang/Challenge.lean`, in the namespace `Challenge`. The proofs are collected in
`lean/LeeYang/Solution.lean`. The last column says what version 2 changed. `D = m + 2` in the code.

| Paper statement | Lean statement | Same statement | Change in version 2 |
|---|---|---|---|
| Theorem 1.1 | `Thm_1_1_a`, `Thm_1_1_b` | Yes | None |
| Theorem 1.2 | `Thm_1_2_a`, `Thm_1_2_b`, `Thm_1_2_c` | Yes | None |
| Theorem 1.3 | `Thm_1_3` | Yes | None |
| Corollary 1.4(a) | `Cor_1_4_a` | Yes | None |
| Corollary 1.4(b) | `Cor_1_4_b` | Yes | None |
| Corollary 1.4(c) | `Cor_1_4_c` | Yes | None |
| Corollary 1.5(a) | `Cor_1_5_a` | Yes | None |
| Corollary 1.5(b) | `Cor_1_5_b` | Yes | None |
| Corollary 1.5(c) | `Cor_1_5_c`, `Cor_1_5_c_dist` | Yes | Added `Cor_1_5_c_dist`, with `d(x, y)` itself and the value zero for unconnected sites. The older form uses every integer `n <= d(x, y)`. |
| Theorem 3.1 | `Thm_3_1` | Yes | None |
| Theorem 4.1 | `Thm_4_1` | Yes | None |
| Theorem 5.1 | `Thm_5_1` | Yes | None |
| Corollary 5.2 | `Cor_5_2` | Yes | None |
| Lemma 2.1 | `Lem_2_1` | Yes | Added the cone property, the equality `diag(1,R)Ω = Ω`, and (d) as a sum of vectors |
| Lemma 2.2 | `Lem_2_2` | Yes | Stated with the set `𝒦` |
| Lemma 2.3 | `Lem_2_3` | Yes | Added that the map and its inverse are holomorphic |
| Lemma 2.4 | `Lem_2_4` | Yes | Added the onto statement for the 1-jet map, and `p(cq)` for complex `c` |
| Lemma 2.5 | `Lem_2_5` | Yes | (a) holds on the whole cone and gives the operator on `𝒫_N`. (b) has `2 <= l <= N` and mean `c`. |
| Generator `Θ` (before Lemma 3.2) | `Generator` | Yes | Added existence and uniqueness |
| Lemma 3.2 | `Lem_3_2` | Yes | Was density only. Now the exceptional set has Lebesgue measure zero. |
| Lemma 3.3 | `Lem_3_3` | Yes | Added the full statement, with the smallest `t₀` and the forbidden families |
| Lemma 3.4 | `Lem_3_4` | Yes | Now for every `σ` and every orthonormal basis |
| Lemma 3.5 | `Lem_3_5` | Yes, and stronger | Now for every `σ`. The conclusion holds for every admissible `e₀`; the paper needs one. |
| Remark 7.1, `D = 3` | `Rem_7_1_three` | Yes | New: the norm, the space `𝒫_N`, formula (7.1), the zero statement |
| Remark 7.1, `D = 2` | `Rem_7_1_two` | Yes | New. The remark now states the factor `4^{-N} binom(2N, N)`. |
| Remark 7.2 | `Rem_7_2` | Yes | New: (7.2), the discriminant, no imaginary zero for `J > 2/(D-2)`, and a zero with `Re z > 0` |
| Remark 7.3, three rotors, `D = 4` | `Rem_7_3` | Yes | New: the exact integral and its two real zeros |
| Remark 7.3, two rotors, `J < 0` | none | Not formalized | New. A proof in the paper replaces a numerical example. |
| Remark 7.4 | none | Not formalized | New. A proof in the paper replaces a computation. |

Lean also does not cover the comparisons with the literature in Section 7 and the historical statements.

`lake build` prints the axioms of `Solution.answer`, `Solution.lemmas` and `Solution.remarks`: `propext`, `Classical.choice`
and `Quot.sound`.
