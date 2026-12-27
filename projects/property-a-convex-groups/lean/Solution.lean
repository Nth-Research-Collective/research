import ArtinFC
import Theorem41
import Hoda

/-!
# Solution: proofs of the statements in `Challenge.lean`

Each theorem has as its type a `Prop` that `Challenge.lean` defines.
-/

universe u v w

namespace PropA.Solution

theorem Theorem_1_1 : PropA.Theorem_1_1.{u} := theorem_1_1
theorem Theorem_1_1_on_space : PropA.Theorem_1_1_on_space.{u} := theorem_1_1_on_space
theorem Theorem_2_1 : PropA.Theorem_2_1.{u} := theorem_2_1
theorem Lemma_3_1 : PropA.Lemma_3_1.{u} := lemma_3_1
theorem Corollary_3_2 : PropA.Corollary_3_2.{u} := corollary_3_2
theorem Lemma_3_3 : PropA.Lemma_3_3.{u} := lemma_3_3
theorem Corollary_3_4 : PropA.Corollary_3_4.{u, v, w} := corollary_3_4
theorem Corollary_3_5 : PropA.Corollary_3_5.{u, v, w} := corollary_3_5
theorem Theorem_4_1 : PropA.Theorem_4_1.{u} := theorem_4_1
theorem Lemma_4_2 : PropA.Lemma_4_2.{u} := lemma_4_2
theorem Proposition_4_3 : PropA.Proposition_4_3.{u} := proposition_4_3

end PropA.Solution
