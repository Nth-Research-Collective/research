import Orthant.ClockTurn

/-! # The signals in one turn (Section 3, "Signals") -/

namespace Orthant
open Set

noncomputable def Net.K2 {ι : Type} [Fintype ι] (n : Net ℝ ι) : ℝ := 60 * n.K1

/-- The breakpoints `σ 0 = t2 ≤ … ≤ σ 25 = t3` and the growth of the signals between them. -/
structure SigTurn {ι : Type} [Fintype ι] (n : Net ℝ ι) (X Y : Crd ι → ℝ → ℝ) (a L e ν : ℝ)
    (t2 t3 : ℝ) (σ : ℕ → ℝ) : Prop where
  σ0 : σ 0 = t2
  σ25 : σ 25 = t3
  le : ∀ k < 25, σ k ≤ σ (k + 1)
  len : ∀ k < 25, |σ (k + 1) - σ k - L / 25| ≤ n.K2 * e
  on : ∀ k < 24, ∀ r t, σ k ≤ r → r ≤ t → t ≤ σ (k + 1) →
    |Sol.sg Y k t - Sol.sg Y k r - 25 * (t - r)| ≤ n.K2 * ν
  off : ∀ k < 24, ∀ r t, t2 ≤ r → r ≤ t → t ≤ t3 → (t ≤ σ k ∨ σ (k + 1) ≤ r) →
    |Sol.sg Y k t - Sol.sg Y k r| ≤ n.K2 * ν
  pre : ∀ k, ∀ r t, a ≤ r → r ≤ t → t ≤ t2 → |Sol.sg Y k t - Sol.sg Y k r| ≤ n.K2 * e
  Tend : ∀ k, X (.T k) t3 ≤ n.K2 * ν

theorem Net.Good.K1_ge {ι : Type} [Fintype ι] {n : Net ℝ ι} (g : n.Good) :
    400 * (1 + n.B) ≤ n.K1 := by
  have h1 := Sol.kc1 g; have h2 := g.B0
  have h3 : (1 + n.B) * 1 ≤ (1 + n.B) * (1 + n.B) := by gcongr; linarith
  have h4 : (1 + n.B) * 2 ≤ (1 + n.B) ^ 2 * (1 + n.kc) :=
    mul_le_mul (by nlinarith) (by linarith) (by norm_num) (by positivity)
  unfold Net.K1; linarith

namespace Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y N : Crd ι → ℝ → ℝ} (h : Sol n X Y N) (g : n.Good)
  {a ν τ L e t1 t2 t3 : ℝ}

include h g in
/-- One timer. -/
theorem timer_turn (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hν : 0 ≤ ν)
    (hN : Osc N ν a (a + 2 * L)) (small : 400 * n.K1 * (τ + ν) ≤ L)
    (C : ClockTurn n X Y a L (τ + ν) ν t1 t2 t3) (k : Fin 24) (hT : X (.T k) a ≤ τ) :
    X (.T k) t3 ≤ (1 + 3 * n.B) * ν ∧ ∃ σ, t2 ≤ σ ∧ σ ≤ t3 ∧
      |σ - t2 - ((k : ℕ) + 1) / 25 * L| ≤ 4 * n.K1 * (τ + ν) ∧
      (∀ r t, t2 ≤ r → r ≤ t → t ≤ σ → Y (.T k) t = Y (.T k) r) ∧
      (∀ r t, σ ≤ r → r ≤ t → t ≤ t3 → |Y (.T k) t - Y (.T k) r - (t - r)| ≤ (4 + 6 * n.B) * ν) := by
  have hB0 := g.B0
  have hK := g.K1_ge
  have at2 : a ≤ t2 := C.h1.trans C.h2
  have t20 : 0 ≤ t2 := ha.trans at2
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((k : ℕ) + 1) / 25 := ⟨_, rfl⟩
  have hk : ((k : ℕ) : ℝ) + 1 ≤ 24 := by exact_mod_cast k.2
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := by positivity
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 24 / 25 := by rw [hκ]; linarith
  have eT : ∀ r t, 0 ≤ r → r ≤ t → X (.T k) t - X (.T k) r = (N (.T k) t - N (.T k) r)
      + (Y (.T k) t - Y (.T k) r) + κ * (n.B * (Y .C1 t - Y .C1 r)) - (Y .C2 t - Y .C2 r) :=
    fun r t h1 h2 => by rw [h.eT k h1 h2, hκ]; ring
  have Bh : ∀ r t, t2 ≤ r → r ≤ t → t ≤ t3 → 0 ≤ κ * (n.B * (Y .C1 t - Y .C1 r)) ∧
      κ * (n.B * (Y .C1 t - Y .C1 r)) ≤ 3 * n.B * ν := fun r t h1 h2 h3 => by
    have q1 := h.mono .C1 r t (t20.trans h1) h2
    have q2 := C.h1post t ⟨h1.trans h2, h3⟩
    have q3 := h.mono .C1 t2 r t20 h1
    have q4 : 0 ≤ n.B * (Y .C1 t - Y .C1 r) := mul_nonneg hB0.le (by linarith)
    have q5 := mul_le_mul_of_nonneg_left (by linarith : Y .C1 t - Y .C1 r ≤ 3 * ν) hB0.le
    exact ⟨mul_nonneg κ0 q4, by nlinarith⟩
  have Nk : ∀ r t, a ≤ r → r ≤ t → t ≤ t3 → _ := fun r t h1 h2 h3 =>
    abs_le.1 (hN (.T k) r t h1 h2 (h3.trans C.end3))
  have e0 : 0 ≤ τ + ν := by linarith
  have K1e : 400 * (1 + n.B) * (τ + ν) ≤ n.K1 * (τ + ν) := mul_le_mul_of_nonneg_right hK e0
  have Bν : n.B * ν ≤ n.B * (τ + ν) := mul_le_mul_of_nonneg_left (by linarith) hB0.le
  have Bν0 : 0 ≤ n.B * ν := by positivity
  have Bτ0 : 0 ≤ n.B * τ := by positivity
  -- the timer at the start of phase 2
  have T2 : |X (.T k) t2 - κ * L| ≤ (3 * n.K1 + 3) * (τ + ν) := by
    have q1 := eT a t2 ha at2
    have q2 := h.q_le g hν (hN.mono le_rfl (C.h3.trans C.end3)) (k + 1) ha at2
    rw [q_succ, q_succ] at q2
    have q3 := h.mono (.T k) a t2 ha at2
    have q4 := Nk a t2 le_rfl at2 C.h3
    have q5 := C.h2pre
    have q6 := h.mono .C2 a t2 ha at2
    have q7 := abs_le.1 C.bh1
    have q8 := mul_le_mul_of_nonneg_left q7.1 κ0
    have q9 := mul_le_mul_of_nonneg_left q7.2 κ0
    have q10 : κ * (n.K1 * (τ + ν)) ≤ 1 * (n.K1 * (τ + ν)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) e0)
    have q11 := h.nonneg (.T k) a ha
    rw [abs_le]; constructor <;> linarith
  have T2' := abs_le.1 T2
  have len3 := abs_le.1 C.len3
  have κL : κ * L ≤ 24 / 25 * L := mul_le_mul_of_nonneg_right κ1 (by nlinarith)
  have hst : t2 ≤ t2 + X (.T k) t2 + (3 + 3 * n.B) * ν := by
    have := h.nonneg (.T k) t2 t20; nlinarith
  have hst3 : t2 + X (.T k) t2 + (3 + 3 * n.B) * ν ≤ t3 := by linarith
  obtain ⟨σ, ⟨h1, h2⟩, z, hc⟩ := (h.refl (.T k)).exists_first_zero t20 hst fun hp => by
    have q1 := eT t2 _ t20 hst
    have q2 := h.flat (.T k) t2 _ t20 hst hp
    have q3 := Nk t2 _ at2 hst hst3
    have q4 := (Bh t2 _ le_rfl hst hst3).2
    have q5 := (abs_le.1 (C.h2post t2 _ le_rfl hst hst3)).1
    linarith
  have hσ3 := h2.trans hst3
  have hσ0 : 0 ≤ σ := t20.trans h1
  have T3 : ∀ t, σ ≤ t → t ≤ t3 → X (.T k) t ≤ (1 + 3 * n.B) * ν := fun t h3 h4 => by
    refine (h.refl (.T k)).val_le hσ0 h3 ?_ fun u hu _ => ?_
    · have q1 := eT σ t hσ0 h3
      have q2 := (h.refl (.T k)).eq σ t hσ0 h3
      have q3 := (Nk σ t (at2.trans h1) h3 h4).2
      have q4 := (Bh σ t h1 h3 h4).2
      have q5 := h.mono .C2 σ t hσ0 h3
      beta_reduce at q2 ⊢
      linarith
    · have q0 := hσ0.trans hu.1
      have q1 := eT u t q0 hu.2
      have q2 := (h.refl (.T k)).eq u t q0 hu.2
      have q3 := (Nk u t (at2.trans (h1.trans hu.1)) hu.2 h4).2
      have q4 := (Bh u t (h1.trans hu.1) hu.2 h4).2
      have q5 := h.mono .C2 u t q0 hu.2
      beta_reduce at q2 ⊢
      linarith
  refine ⟨T3 t3 hσ3 le_rfl, σ, h1, hσ3, ?_, fun r t r1 r2 r3 => ?_, fun r t r1 r2 r3 => ?_⟩
  · have q1 := eT t2 σ t20 h1
    have q2 := hc σ h1 le_rfl
    have q3 := Nk t2 σ at2 h1 hσ3
    have q4 := (Bh t2 σ le_rfl h1 hσ3).1
    have q5 := (abs_le.1 (C.h2post t2 σ le_rfl h1 hσ3)).2
    rw [← hκ, abs_le]; constructor <;> linarith
  · rw [hc t (r1.trans r2) r3, hc r r1 (r2.trans r3)]
  · have q0 := hσ0.trans r1
    have q1 := eT r t q0 r2
    have q2 := T3 t (r1.trans r2) r3
    have q3 := T3 r r1 (r2.trans r3)
    have q4 := h.nonneg (.T k) t (q0.trans r2)
    have q5 := h.nonneg (.T k) r q0
    have q6 := Nk r t (at2.trans (h1.trans r1)) r2 r3
    have q7 := Bh r t (h1.trans r1) r2 r3
    have q8 := abs_le.1 (C.h2post r t (h1.trans r1) r2 r3)
    rw [abs_le]; constructor <;> linarith [q6.1, q6.2, q7.1, q7.2, q8.1, q8.2]

include h g in
theorem sig_turn (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hν : 0 ≤ ν)
    (hN : Osc N ν a (a + 2 * L)) (small : 400 * n.K1 * (τ + ν) ≤ L)
    (C : ClockTurn n X Y a L (τ + ν) ν t1 t2 t3) (hT : ∀ k, X (.T k) a ≤ τ) :
    ∃ σ, SigTurn n X Y a L (τ + ν) ν t2 t3 σ := by
  have hB0 := g.B0
  have hK := g.K1_ge
  have at2 : a ≤ t2 := C.h1.trans C.h2
  have t20 : 0 ≤ t2 := ha.trans at2
  have e0 : 0 ≤ τ + ν := by linarith
  have hK0 : 0 ≤ n.K1 := by linarith
  have K1e : 0 ≤ n.K1 * (τ + ν) := by positivity
  have K1ν : 400 * (1 + n.B) * ν ≤ n.K1 * ν := mul_le_mul_of_nonneg_right hK hν
  have Bν0 : 0 ≤ n.B * ν := by positivity
  have len3 := abs_le.1 C.len3
  -- one statement for `q_0 = h_2` and for all timers
  have key : ∀ k : ℕ, ∃ σ, k ≤ 24 → t2 ≤ σ ∧ σ ≤ t3 ∧ (k = 0 → σ = t2) ∧
      |σ - t2 - k / 25 * L| ≤ 4 * n.K1 * (τ + ν) ∧
      (∀ r t, t2 ≤ r → r ≤ t → t ≤ σ → q Y k t = q Y k r) ∧
      (∀ r t, σ ≤ r → r ≤ t → t ≤ t3 → |q Y k t - q Y k r - (t - r)| ≤ (4 + 6 * n.B) * ν) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨t2, fun _ => ⟨le_rfl, C.h3, fun _ => rfl, ?_, fun r t r1 r2 r3 => ?_, fun r t r1 r2 r3 => ?_⟩⟩
      · simp only [CharP.cast_eq_zero, zero_div, zero_mul, sub_self, abs_zero]; positivity
      · rw [le_antisymm (r2.trans r3) r1, le_antisymm r3 (r1.trans r2)]
      · rw [q_zero 0 rfl, q_zero 0 rfl]
        exact (C.h2post r t r1 r2 r3).trans (by linarith)
    · by_cases hk' : k ≤ 24
      · obtain ⟨-, σ, h1, h2, h3, h4, h5⟩ :=
          h.timer_turn g ha hτ hν hN small C ⟨k - 1, by omega⟩ (hT _)
        have hkk : k - 1 + 1 = k := Nat.sub_add_cancel hk
        have hq : ∀ t, q Y k t = Y (.T ⟨k - 1, by omega⟩) t := fun t => by
          have := q_succ (Y := Y) ⟨k - 1, by omega⟩ t; simpa [hkk] using this
        refine ⟨σ, fun _ => ⟨h1, h2, fun h => by omega, ?_, fun r t => ?_, fun r t => ?_⟩⟩
        · have : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast hkk
          simpa [this] using h3
        · rw [hq, hq]; exact h4 r t
        · rw [hq, hq]; exact h5 r t
      · exact ⟨0, fun h => absurd h hk'⟩
  choose s hs using key
  have ord : ∀ k < 24, s k ≤ s (k + 1) ∧ |s (k + 1) - s k - L / 25| ≤ 8 * n.K1 * (τ + ν) := fun k hk => by
    have q1 := abs_le.1 (hs k (by omega)).2.2.2.1
    have q2 := abs_le.1 (hs (k + 1) (by omega)).2.2.2.1
    push_cast at q2
    refine ⟨by linarith, ?_⟩
    rw [abs_le]; constructor <;> linarith
  have K2 : n.K2 = 60 * n.K1 := rfl
  have hle24 : ∀ k ≤ 24, (if k = 25 then t3 else s k) = s k := fun k hk => if_neg (by omega)
  refine ⟨fun k => if k = 25 then t3 else s k, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (hs 0 (by omega)).2.2.1 rfl
  · intro k hk
    rcases Nat.lt_or_ge k 24 with h' | h'
    · rw [hle24 k (by omega), hle24 (k + 1) (by omega)]; exact (ord k h').1
    · obtain rfl : k = 24 := by omega
      simpa using (hs 24 le_rfl).2.1
  · intro k hk
    rw [K2]
    rcases Nat.lt_or_ge k 24 with h' | h'
    · rw [hle24 k (by omega), hle24 (k + 1) (by omega)]; exact (ord k h').2.trans (by linarith)
    · obtain rfl : k = 24 := by omega
      have q1 := abs_le.1 (hs 24 le_rfl).2.2.2.1
      push_cast at q1
      simp only [if_true, Nat.reduceAdd, show ¬ (24 = 25) by omega, if_false]
      rw [abs_le]; constructor <;> linarith
  · intro k hk r t r1 r2 r3
    rw [hle24 k (by omega)] at r1; rw [hle24 (k + 1) (by omega)] at r3
    have q1 := abs_le.1 ((hs k (by omega)).2.2.2.2.2 r t r1 r2 (r3.trans (hs (k + 1) (by omega)).2.1))
    have q2 := (hs (k + 1) (by omega)).2.2.2.2.1 r t ((hs k (by omega)).1.trans r1) r2 r3
    rw [sg_def, sg_def, q2, K2, abs_le]; constructor <;> linarith
  · intro k hk r t r1 r2 r3 r4
    rw [hle24 k (by omega), hle24 (k + 1) (by omega)] at r4
    rw [K2]
    rcases r4 with r4 | r4
    · rw [sg_def, sg_def, (hs k (by omega)).2.2.2.2.1 r t r1 r2 r4,
        (hs (k + 1) (by omega)).2.2.2.2.1 r t r1 r2 (r4.trans (ord k hk).1), sub_self, abs_zero]
      positivity
    · have q1 := abs_le.1 ((hs k (by omega)).2.2.2.2.2 r t ((ord k hk).1.trans r4) r2 r3)
      have q2 := abs_le.1 ((hs (k + 1) (by omega)).2.2.2.2.2 r t r4 r2 r3)
      rw [sg_def, sg_def, abs_le]; constructor <;> linarith
  · intro k r t r1 r2 r3
    have q1 := h.sg_abs g hν (hN.mono r1 (r3.trans (C.h3.trans C.end3))) k (ha.trans r1) r2
    have q2 := h.mono .C2 a r ha r1
    have q3 := h.mono .C2 t t2 (ha.trans (r1.trans r2)) r3
    have q4 := C.h2pre
    have q5 : 1 * (τ + ν) ≤ n.K1 * (τ + ν) := mul_le_mul_of_nonneg_right (by linarith) e0
    rw [K2]; linarith
  · intro k
    have := (h.timer_turn g ha hτ hν hN small C k (hT k)).1
    rw [K2]; linarith

end Sol
end Orthant
