import Orthant.TurnLemma

/-! # The turn lemma for a clean state (Proposition 3.2 of the paper) -/

namespace Orthant
open Set Finset Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι}

/-- One turn from a `τ`-clean state with small noise: all conclusions at the end time `b`. -/
structure TurnEnd (n : Net ℝ ι) (X : Crd ι → ℝ → ℝ) (K a b τ ν : ℝ) : Prop where
  time : a + n.B * X .C1 a / 2 ≤ b ∧ b ≤ a + 2 * (n.B * X .C1 a)
  time2 : b ≤ a + (n.B + 2) * X .C1 a + K * (τ + ν)
  clean : Clean n X b (K * ν)
  low : n.B * X .C1 a / 4 ≤ n.B * X .C1 b
  len : |n.B * X .C1 b - (n.B * X .C1 a / 2 + n.M * max 0 (n.η * (n.B * X .C1 a)
    + n.phi (n.F (n.B * X .C1 a) fun j => X (.s j) a) - n.phi (fun j => X (.s j) a) - X .c a))| ≤ K * (τ + ν)
  mem : ∀ j, n.lev j = 0 → |X (.s j) b - n.F (n.B * X .C1 a) (fun j => X (.s j) a) j| ≤ K * (τ + ν)
  back : |X .c b - max 0 (X .c a + n.phi (fun j => X (.s j) a)
    - n.phi (n.F (n.B * X .C1 a) fun j => X (.s j) a) - n.η * (n.B * X .C1 a))| ≤ K * (τ + ν)
  back0 : X .c a + n.phi (fun j => X (.s j) a) - n.phi (n.F (n.B * X .C1 a) fun j => X (.s j) a)
    - n.η * (n.B * X .C1 a) ≤ -(K * (τ + ν)) → X .c b ≤ K * ν
  big : ∀ u ∈ Icc a b, n.B * X .C1 a / K ≤ X .C0 u + X .C1 u + X .C2 u

theorem Net.Good.turn (g : n.Good) : ∃ K, 1 ≤ K ∧ ∀ X Y N, Sol n X Y N → ∀ a τ ν, 0 ≤ a → 0 ≤ τ → 0 ≤ ν →
    0 < n.B * X .C1 a → Clean n X a τ → Osc N ν a (a + 2 * (n.B * X .C1 a)) →
    K * (τ + ν) ≤ n.B * X .C1 a → ∃ b, TurnEnd n X K a b τ ν := by
  obtain ⟨K, hK1, hK⟩ := TB.turn g
  have k1 := g.K1_ge; have hB := g.B0
  refine ⟨K + 400 * n.K1, by linarith, fun X Y N h a τ ν ha hτ hν hL hc hN small => ?_⟩
  have e0 : 0 ≤ τ + ν := by linarith
  have s1 : 0 ≤ n.K1 * (τ + ν) := mul_nonneg (by linarith) e0
  have s2 : 0 ≤ K * (τ + ν) := mul_nonneg (by linarith) e0
  have s3 : 0 ≤ n.K1 * ν := mul_nonneg (by linarith) hν
  obtain ⟨t1, t2, t3, C⟩ := h.clock_turn g ha hL hτ hν hN hc.C0 hc.C2 rfl (by linarith)
  obtain ⟨σ, S⟩ := h.sig_turn g ha hτ hν hN (by linarith) C hc.T
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
    hK ⟨X, Y, N, a, _, τ, ν, t1, t2, t3, σ, h, ha, hL, hτ, hν, hN, C, S⟩ ⟨hc.gate, hc.mem⟩ (by
      change K * (τ + ν) ≤ _; linarith)
  have le : K * (τ + ν) ≤ (K + 400 * n.K1) * (τ + ν) := by linarith
  have leν : K * ν ≤ (K + 400 * n.K1) * ν := by linarith
  refine ⟨t3, ⟨?_, C.end3⟩, ?_, ⟨r1.C0.trans leν, r1.C2.trans leν, fun k => (r1.T k).trans leν,
    fun j hj => ⟨((r1.gate j hj).1).trans leν, ((r1.gate j hj).2).trans leν⟩, r1.mem⟩, r2, r3.trans le,
    fun j hj => (r4 j hj).trans le, r5.trans le, fun hh => (r6 ?_).trans leν, fun u hu => ?_⟩
  · have := (abs_le.1 C.len3).1; have := C.h1; have := C.h2; linarith
  · have e1 := (abs_le.1 C.len1).2; have e2 := (abs_le.1 C.len2).2; have e3 := (abs_le.1 C.len3).2
    rw [mul_div_cancel_left₀ _ hB.ne'] at e1 e2
    linarith
  · change _ ≤ -(K * (τ + ν))
    exact hh.trans (by linarith)
  · refine le_trans ?_ (r7 u hu)
    exact div_le_div_of_nonneg_left hL.le (by linarith) (by linarith)

end Orthant
