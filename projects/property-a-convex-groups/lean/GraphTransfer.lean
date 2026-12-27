import GraphDescent
import Transfer
import Challenge

/-!
# Transfer from an auxiliary graph with labels

This is the use of Lemma 3.3 in Section 4.
-/

open Set

universe u

namespace PropA

theorem HasLabels.cancellationConclusion {V W : Type u} {G : SimpleGraph V} (hG : G.Connected)
    {H : SimpleGraph W} (hH : H.Connected) (hD : BoundedDegree G) (hD' : BoundedDegree H)
    (hL : HasLabels H) (f : V → W) {b : ℕ} (h1 : ∀ v w, G.Adj v w → H.dist (f v) (f w) ≤ 2)
    (h2 : ∀ v w, G.dist v w ≤ b * (H.dist (f v) (f w) + 1)) : CancellationConclusion G hG := by
  have := hG.nonempty
  have := hH.nonempty
  let _ := graphMetric G hG
  let _ := graphMetric H hH
  have hm : MainConclusion W := (hL.descentSystem hH hD').some.mainConclusion (graph_ulf hH hD')
  have h3 : ∀ {v w} (p : G.Walk v w), H.dist (f v) (f w) ≤ 2 * p.length := by
    intro v w p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := hH.dist_triangle (u := f _) (v := f _) (w := f _) |>.trans
        (add_le_add (h1 _ _ h) ih)
      rw [SimpleGraph.Walk.length_cons]; omega
  have key := lemma_3_3 V W (graph_ulf hG hD) (graph_ulf hH hD') f 2 (b + 1) (by norm_num)
    (by have : (0 : ℝ) ≤ b := b.cast_nonneg
        linarith) (fun v w => by
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
      have := h3 p
      rw [hp] at this
      show (H.dist (f v) (f w) : ℝ) ≤ 2 * (G.dist v w : ℝ)
      exact_mod_cast this) (fun v w => by
      show (G.dist v w : ℝ) ≤ (b + 1) * ((H.dist (f v) (f w) : ℝ) + 1)
      have := (h2 v w).trans (Nat.mul_le_mul_right _ b.le_succ)
      exact_mod_cast this)
  exact ⟨key.1 hm.2.1, (key.2 hm.2.2.2.1).2⟩

end PropA
