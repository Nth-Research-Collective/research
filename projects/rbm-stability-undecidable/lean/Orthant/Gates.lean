import Orthant.Signals

/-! # Rules for the gates in one turn (rules (R1), (R2) of Section 3) -/

namespace Orthant
open Set Finset

noncomputable def Net.K3 {ι : Type} [Fintype ι] (n : Net ℝ ι) : ℝ :=
  2 + n.D * n.K2 + n.wS * (2 + n.D * n.K2) + (3 * n.lam + 6 * n.bS) * n.K2

theorem Net.Good.K2_pos {ι : Type} [Fintype ι] {n : Net ℝ ι} (g : n.Good) : 1 ≤ n.K2 := by
  have := g.K1_ge; have := g.B0; unfold Net.K2; linarith

/-- `n`, a path and a turn from `a` to `t3` with clean clock and timers. Nothing is assumed about the gates. -/
structure TB {ι : Type} [Fintype ι] (n : Net ℝ ι) where
  (X Y N : Crd ι → ℝ → ℝ)
  (a L τ ν t1 t2 t3 : ℝ)
  σ : ℕ → ℝ
  h : Sol n X Y N
  ha : 0 ≤ a
  hL : 0 < L
  hτ : 0 ≤ τ
  hν : 0 ≤ ν
  hN : Osc N ν a (a + 2 * L)
  C : ClockTurn n X Y a L (τ + ν) ν t1 t2 t3
  S : SigTurn n X Y a L (τ + ν) ν t2 t3 σ

namespace TB
open Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} (d : TB n) (g : n.Good)

theorem at2 : d.a ≤ d.t2 := d.C.h1.trans d.C.h2
theorem t20 : 0 ≤ d.t2 := d.ha.trans d.at2
theorem hN' {r t : ℝ} (h1 : d.a ≤ r) (h2 : t ≤ d.t3) : Osc d.N d.ν r t :=
  d.hN.mono h1 (h2.trans d.C.end3)

theorem σ_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 25) : d.σ i ≤ d.σ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (d.S.le k (by omega))
theorem σ_ge {i : ℕ} (hi : i ≤ 25) : d.t2 ≤ d.σ i := by
  rw [← d.S.σ0]; exact d.σ_mono (Nat.zero_le _) hi
theorem σ_le {i : ℕ} (hi : i ≤ 25) : d.σ i ≤ d.t3 := by
  rw [← d.S.σ25]; exact d.σ_mono hi le_rfl

include g
/-- Signals are nondecreasing up to noise. -/
theorem sg_mono {k : ℕ} (hk : k < 24) {r t : ℝ} (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3) :
    -(3 * n.K2 * d.ν) ≤ sg d.Y k t - sg d.Y k r := by
  have K0 : 0 ≤ n.K2 * d.ν := mul_nonneg (by linarith [g.K2_pos]) d.hν
  have off := d.S.off k hk
  have on := d.S.on k hk
  have hl := d.S.le k (by omega)
  -- cut `[r,t]` at `σ k` and `σ (k+1)`
  let p := max r (min t (d.σ k))
  let q := max p (min t (d.σ (k + 1)))
  have rp : r ≤ p := le_max_left _ _
  have pt : p ≤ t := max_le h2 (min_le_left _ _)
  have pq : p ≤ q := le_max_left _ _
  have qt : q ≤ t := max_le pt (min_le_left _ _)
  have a1 : |sg d.Y k p - sg d.Y k r| ≤ n.K2 * d.ν := by
    by_cases h : p = r
    · rw [h, sub_self, abs_zero]; exact K0
    · have : p = min t (d.σ k) := by
        rcases max_choice r (min t (d.σ k)) with h' | h'
        · exact absurd h' h
        · exact h'
      exact off r p h1 rp (pt.trans h3) (Or.inl (this.trans_le (min_le_right _ _)))
  have a2 : -(n.K2 * d.ν) ≤ sg d.Y k q - sg d.Y k p := by
    by_cases h : q = p
    · rw [h, sub_self]; linarith
    · have hq : q = min t (d.σ (k + 1)) := by
        rcases max_choice p (min t (d.σ (k + 1))) with h' | h'
        · exact absurd h' h
        · exact h'
      have hp : d.σ k ≤ p := by
        by_contra hc; push Not at hc
        have h4 : min t (d.σ k) ≤ p := le_max_right _ _
        have h5 : t ≤ p := by
          rcases min_choice t (d.σ k) with h' | h' <;> rw [h'] at h4
          · exact h4
          · exact absurd h4 (not_le.2 hc)
        exact h (le_antisymm (qt.trans h5) pq)
      have := (abs_le.1 (on p q hp pq (hq.trans_le (min_le_right _ _)))).1
      linarith
  have a3 : |sg d.Y k t - sg d.Y k q| ≤ n.K2 * d.ν := by
    by_cases h : q = t
    · rw [h, sub_self, abs_zero]; exact K0
    · refine off q t (h1.trans (rp.trans pq)) qt h3 (Or.inr ?_)
      have h4 : min t (d.σ (k + 1)) ≤ q := le_max_right _ _
      rcases min_choice t (d.σ (k + 1)) with h' | h' <;> rw [h'] at h4
      · exact absurd (le_antisymm qt h4) h
      · exact h4
  linarith [(abs_le.1 a1).1, (abs_le.1 a3).1]

/-- A signal grows by `L` in its own interval, up to errors. -/
theorem sg_total {k : ℕ} (hk : k < 24) :
    |sg d.Y k (d.σ (k + 1)) - sg d.Y k (d.σ k) - d.L| ≤ 26 * n.K2 * (d.τ + d.ν) := by
  have h1 := abs_le.1 (d.S.on k hk _ _ le_rfl (d.S.le k (by omega)) le_rfl)
  have h2 := abs_le.1 (d.S.len k (by omega))
  have h3 : n.K2 * d.ν ≤ n.K2 * (d.τ + d.ν) :=
    mul_le_mul_of_nonneg_left (by linarith [d.hτ]) (by linarith [g.K2_pos])
  rw [abs_le]; constructor <;> linarith

omit g in
theorem rsI_lt {p : ℕ} (hp : p < 8) : rsI p < 24 := by unfold rsI; split_ifs <;> omega
omit g in
theorem upI_lt {p : ℕ} (hp : p < 8) : upI p < 24 := by unfold upI; split_ifs <;> omega
omit g in
theorem dnI_lt {p : ℕ} (hp : p < 8) : dnI p < 24 := by unfold dnI; split_ifs <;> omega

/-- `[r,t]` lies outside interval `k`. -/
def Out (d : TB n) (k : ℕ) (r t : ℝ) : Prop := t ≤ d.σ k ∨ d.σ (k + 1) ≤ r

omit g in
theorem Out.sub {d : TB n} {k : ℕ} {r t r' t' : ℝ} (h : d.Out k r t) (h1 : r ≤ r') (h2 : t' ≤ t) :
    d.Out k r' t' := h.elim (fun h => Or.inl (h2.trans h)) fun h => Or.inr (h.trans h1)

variable {j : ι} {r t : ℝ}

/-- Outside its reset a store does not fall, and `v_j` does not grow, up to noise. -/
theorem s_out (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3) (ho : d.Out (rsI (n.lev j)) r t) :
    -((1 + n.D * n.K2) * d.ν) ≤ d.X (.s j) t - d.X (.s j) r ∧
      d.Y (.s j) t - d.Y (.s j) r ≤ (1 + n.D * n.K2) * d.ν := by
  have h0 := d.t20.trans h1
  have hD := g.D0
  have hk := rsI_lt (g.lev_lt j)
  have hν := d.hν
  have hK := g.K2_pos
  have hN := d.hN' (d.at2.trans h1) h3
  constructor
  · have e1 := d.h.es j h0 h2
    have e2 := mul_le_mul_of_nonneg_left (abs_le.1 (d.S.off _ hk r t h1 h2 h3 ho)).2 hD.le
    have e3 := d.h.mono (.z j) r t h0 h2
    have e4 := d.h.mono (.s j) r t h0 h2
    have e5 := (abs_le.1 (hN (.s j) r t le_rfl h2 le_rfl)).1
    linarith
  · refine (d.h.refl (.s j)).push_le h0 h2 (by positivity) fun u hu _ => ?_
    have e1 := d.h.es j h0 hu.1
    have e2 := (d.h.refl (.s j)).eq r u h0 hu.1
    have e3 := d.h.mono (.z j) r u h0 hu.1
    have e4 := mul_le_mul_of_nonneg_left
      (abs_le.1 (d.S.off _ hk r u h1 hu.1 (hu.2.trans h3) (ho.sub le_rfl hu.2))).2 hD.le
    have e5 := (abs_le.1 (hN (.s j) r u le_rfl hu.1 hu.2)).1
    have e6 := d.h.nonneg (.s j) r h0
    beta_reduce at e1 e2 ⊢
    linarith

omit g in
/-- If the sensor regulator grows, compare with a time at which the sensor is `0`. -/
theorem push_le' {x ξ y : ℝ → ℝ} (h : Refl x ξ y) {s t M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hM : 0 ≤ M)
    (hb : ∀ u ∈ Icc s t, x u = 0 → y u - y s ≤ M) : y t - y s ≤ M := by
  rcases (h.mono s t hs hst).eq_or_lt with e | hlt
  · linarith
  · obtain ⟨u, hu, hx, hy⟩ := h.last_push hs hst hlt
    linarith [hb u hu hx]

omit g in
theorem dn_eq (p : ℕ) : dnI p = upI p + 1 ∨ p = 0 ∧ dnI p = upI p + 1 := by
  left; unfold dnI upI; split_ifs <;> omega

theorem K3_le : 1 + n.D * n.K2 ≤ n.K3 ∧ 0 ≤ n.K3 := by
  have := g.D0; have := g.K2_pos; have := g.wS0; have := g.lam0; have := g.bS0
  have h1 : 0 ≤ n.D * n.K2 := by positivity
  have h2 : 0 ≤ n.wS * (2 + n.D * n.K2) := by positivity
  have h3 : 0 ≤ (3 * n.lam + 6 * n.bS) * n.K2 := by positivity
  unfold Net.K3; constructor <;> linarith

/-- Rule (R1), in a form that also covers the own intervals of the gate: if no gate that `j` reads is
reset, only the own signals can push the sensor. -/
theorem R1 (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3)
    (ho : ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t) :
    d.Y (.z j) t - d.Y (.z j) r ≤ n.lam * (sg d.Y (rsI (n.lev j)) t - sg d.Y (rsI (n.lev j)) r)
      + n.b j * (sg d.Y (upI (n.lev j)) t - sg d.Y (upI (n.lev j)) r) + 2 * n.K3 * d.ν := by
  have h0 := d.t20.trans h1
  have hν := d.hν
  have hK := g.K2_pos
  have hb := g.b0 j
  have hbS := g.b_le j
  have hl := g.lam0
  have hw := g.wS0
  have hD := g.D0
  have hN := d.hN' (d.at2.trans h1) h3
  have kr := rsI_lt (g.lev_lt j)
  have ku := upI_lt (g.lev_lt j)
  have kd := dnI_lt (g.lev_lt j)
  have hKν : 0 ≤ n.K2 * d.ν := by positivity
  have bK : n.b j * (n.K2 * d.ν) ≤ n.bS * (n.K2 * d.ν) := mul_le_mul_of_nonneg_right hbS hKν
  have bK0 : 0 ≤ n.b j * (n.K2 * d.ν) := by positivity
  have lK0 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
  have wK0 : 0 ≤ n.wS * ((2 + n.D * n.K2) * d.ν) := by positivity
  have DK0 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
  have m1 := mul_le_mul_of_nonneg_left (d.sg_mono g kr h1 h2 h3) hl.le
  have m2 := mul_le_mul_of_nonneg_left (d.sg_mono g ku h1 h2 h3) hb
  have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + n.wS * ((2 + n.D * n.K2) * d.ν)
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
  refine push_le' (d.h.refl (.z j)) h0 h2 (by linarith) fun u hu hz => ?_
  have hN' := hN.mono le_rfl hu.2
  have u3 := hu.2.trans h3
  have e1 := d.h.ez j h0 hu.1
  have e2 := d.h.nonneg (.z j) r h0
  have e3 := (abs_le.1 (hN' (.z j) r u le_rfl hu.1 le_rfl)).1
  have e4 := d.h.sum_w_ge g (κ := (2 + n.D * n.K2) * d.ν) j
    (fun i => (d.X (.s i) u - d.X (.s i) r) - (d.N (.s i) u - d.N (.s i) r)) (by positivity) fun i hi => by
      have f1 := (d.s_out g h1 hu.1 u3 ((ho i hi).sub le_rfl hu.2)).1
      have f2 := (abs_le.1 (hN' (.s i) r u le_rfl hu.1 le_rfl)).2
      linarith
  have m3 := mul_le_mul_of_nonneg_left (d.sg_mono g kr (h1.trans hu.1) hu.2 h3) hl.le
  have m4 := mul_le_mul_of_nonneg_left (d.sg_mono g ku (h1.trans hu.1) hu.2 h3) hb
  have m5 := mul_le_mul_of_nonneg_left (d.sg_mono g kd h1 hu.1 u3) hb
  beta_reduce at e1 e4
  linarith

/-- Rule (R2): outside the own write and reset, the sensor passes at most `-E_j` to the store. -/
theorem R2 (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3)
    (hu : d.Out (upI (n.lev j)) r t) (hr : d.Out (rsI (n.lev j)) r t) :
    d.Y (.z j) t - d.Y (.z j) r ≤ max 0 (-E n d.X j r) + n.K3 * d.ν := by
  have h0 := d.t20.trans h1
  have hν := d.hν
  have hK := g.K2_pos
  have hb := g.b0 j
  have hbS := g.b_le j
  have hl := g.lam0
  have hw := g.wS0
  have hD := g.D0
  have hN := d.hN' (d.at2.trans h1) h3
  have kr := rsI_lt (g.lev_lt j)
  have ku := upI_lt (g.lev_lt j)
  have kd := dnI_lt (g.lev_lt j)
  have hKν : 0 ≤ n.K2 * d.ν := by positivity
  have bK : n.b j * (n.K2 * d.ν) ≤ n.bS * (n.K2 * d.ν) := mul_le_mul_of_nonneg_right hbS hKν
  have bK0 : 0 ≤ n.b j * (n.K2 * d.ν) := by positivity
  have lK0 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
  have DK0 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
  have wν0 : 0 ≤ n.wS * d.ν := by positivity
  have wK0 : 0 ≤ n.wS * (n.D * (n.K2 * d.ν)) := by positivity
  have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + 2 * (n.wS * d.ν) + n.wS * (n.D * (n.K2 * d.ν))
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
  have hm := le_max_left 0 (-E n d.X j r)
  refine push_le' (d.h.refl (.z j)) h0 h2 (by linarith) fun u hu' hz => ?_
  have hN' := hN.mono le_rfl hu'.2
  have u3 := hu'.2.trans h3
  have e1 := d.h.eE j h0 hu'.1
  have e2 : E n d.X j u ≤ 0 := by
    unfold E; rw [hz]
    have : 0 ≤ ∑ i, n.w j i * d.X (.s i) u :=
      Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (d.h.nonneg _ _ (h0.trans hu'.1))
    linarith
  have e3 := (abs_le.1 (hN' (.z j) r u le_rfl hu'.1 le_rfl)).1
  have e4 := d.h.sum_w_ge g (κ := d.ν) j (fun i => -(d.N (.s i) u - d.N (.s i) r)) hν fun i _ => by
    linarith [(abs_le.1 (hN' (.s i) r u le_rfl hu'.1 le_rfl)).2]
  simp only [mul_neg, Finset.sum_neg_distrib] at e4
  have m3 := mul_le_mul_of_nonneg_left
    (abs_le.1 (d.S.off _ kr r u h1 hu'.1 u3 (hr.sub le_rfl hu'.2))).2 hl.le
  have m4 := mul_le_mul_of_nonneg_left
    (abs_le.1 (d.S.off _ ku r u h1 hu'.1 u3 (hu.sub le_rfl hu'.2))).2 hb
  have m5 := mul_le_mul_of_nonneg_left (d.sg_mono g kd h1 hu'.1 u3) hb
  have := le_max_right 0 (-E n d.X j r)
  linarith

end TB
end Orthant
