import Orthant.Stage1

/-! # Turns without noise and without dirt in the timers (Section 4.3 of the paper) -/

namespace Orthant
open Set Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι}

/-- The potential of one gate: content of the store, plus what the sensor still owes to the store. -/
noncomputable def Psi (n : Net ℝ ι) (X : Crd ι → ℝ → ℝ) (j : ι) (t : ℝ) : ℝ :=
  X (.s j) t + max 0 (-E n X j t)

/-- Lemma 4.6, for times `r ≤ t` between which the signals are nondecreasing. -/
theorem Sol.Psi_le {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) (g : n.Good) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (j : ι)
    (hm : ∀ k < 24, ∀ u ∈ Icc r t, sg Y k r ≤ sg Y k u ∧ sg Y k u ≤ sg Y k t) :
    Psi n X j t - Psi n X j r ≤ Y (.s j) t - Y (.s j) r
      - (n.D - n.lam) * (sg Y (rsI (n.lev j)) t - sg Y (rsI (n.lev j)) r)
      + n.b j * (sg Y (upI (n.lev j)) t - sg Y (upI (n.lev j)) r) ∧
    Y (.s j) t - Y (.s j) r ≤ n.D * (sg Y (rsI (n.lev j)) t - sg Y (rsI (n.lev j)) r) := by
  have hl := g.lam0; have hD := g.D0; have hb := g.b0 j
  have m1 := hm _ (TB.rsI_lt (g.lev_lt j))
  have m2 := hm _ (TB.upI_lt (g.lev_lt j))
  have m3 := hm _ (TB.dnI_lt (g.lev_lt j))
  have sE : ∀ u ∈ Icc r t, (X (.s j) u - E n X j u) - (X (.s j) r - E n X j r) =
      Y (.s j) u - Y (.s j) r - (n.D - n.lam) * (sg Y (rsI (n.lev j)) u - sg Y (rsI (n.lev j)) r)
      + n.b j * (sg Y (upI (n.lev j)) u - sg Y (upI (n.lev j)) r)
      - n.b j * (sg Y (dnI (n.lev j)) u - sg Y (dnI (n.lev j)) r) := fun u hu => by
    have e1 := h.es j hr hu.1
    have e2 := h.eE j hr hu.1
    simp only [sub_zero, mul_zero, Finset.sum_const_zero] at e1 e2
    linarith
  have P0 : X (.s j) r - E n X j r ≤ Psi n X j r := by
    unfold Psi; linarith [le_max_right 0 (-E n X j r)]
  have P1 : X (.s j) r ≤ Psi n X j r := by unfold Psi; linarith [le_max_left 0 (-E n X j r)]
  constructor
  · rcases le_total (E n X j t) 0 with hE | hE
    · have e : Psi n X j t = X (.s j) t - E n X j t := by
        unfold Psi; rw [max_eq_right (by linarith)]; ring
      have q := sE t ⟨hrt, le_rfl⟩
      have := mul_nonneg hb (sub_nonneg.2 (m3 t ⟨hrt, le_rfl⟩).1)
      linarith
    · have e : Psi n X j t = X (.s j) t := by unfold Psi; rw [max_eq_left (by linarith)]; ring
      rcases (h.mono (.z j) r t hr hrt).eq_or_lt with hy | hy
      · have e1 := h.es j hr hrt
        have a1 := mul_nonneg hl.le (sub_nonneg.2 (m1 t ⟨hrt, le_rfl⟩).1)
        have a2 := mul_nonneg hb (sub_nonneg.2 (m2 t ⟨hrt, le_rfl⟩).1)
        rw [← hy] at e1
        linarith
      · obtain ⟨u, hu, z0, yu⟩ := (h.refl (.z j)).last_push hr hrt hy
        have u0 := hr.trans hu.1
        have q := sE u hu
        have e1 := h.es j u0 hu.2
        have a1 := mul_nonneg hl.le (sub_nonneg.2 (m1 u hu).2)
        have a2 := mul_le_mul_of_nonneg_left (m2 u hu).2 hb
        have a3 := mul_nonneg hb (sub_nonneg.2 (m3 u hu).1)
        have Eu : E n X j u ≤ 0 := by
          unfold E; rw [z0]
          have : 0 ≤ ∑ i, n.w j i * X (.s i) u :=
            Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (h.nonneg _ _ u0)
          linarith
        rw [yu] at e1
        linarith
  · refine (h.refl (.s j)).push_le hr hrt (mul_nonneg hD.le (sub_nonneg.2 (m1 t ⟨hrt, le_rfl⟩).1)) fun u hu _ => ?_
    have e1 := h.es j hr hu.1
    have e2 := (h.refl (.s j)).eq _ _ hr hu.1
    have a1 := mul_le_mul_of_nonneg_left (m1 u hu).2 hD.le
    have a2 := h.mono (.z j) r u hr hu.1
    have a3 := h.nonneg (.s j) r hr
    beta_reduce at e2 ⊢
    linarith

namespace TB
variable (d : TB n) (g : n.Good) (z : d.τ = 0 ∧ d.ν = 0) {j : ι} {r t : ℝ}
include z
theorem e_zero : d.e = 0 := by unfold e; rw [z.1, z.2]; ring

/-- Signals are constant before `t2`. -/
theorem sg_pre (k : ℕ) (h1 : d.a ≤ t) (h2 : t ≤ d.t2) : sg d.Y k t = sg d.Y k d.a := by
  have := d.S.pre k _ _ le_rfl h1 h2
  rw [z.1, z.2, add_zero, mul_zero, abs_nonpos_iff] at this; linarith
theorem sg_off {k : ℕ} (hk : k < 24) (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3) (ho : d.Out k r t) :
    sg d.Y k t = sg d.Y k r := by
  have := d.S.off k hk r t h1 h2 h3 ho
  rw [z.2, mul_zero, abs_nonpos_iff] at this; linarith
include g
theorem sg_mono0 {k : ℕ} (hk : k < 24) (h1 : d.a ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3) :
    sg d.Y k r ≤ sg d.Y k t := by
  have key : ∀ t, d.t2 ≤ t → t ≤ d.t3 → ∀ r, d.t2 ≤ r → r ≤ t → sg d.Y k r ≤ sg d.Y k t := fun t _ h3 r h1 h2 => by
    have := d.sg_mono g hk h1 h2 h3
    rw [z.2, mul_zero, neg_zero] at this; linarith
  rcases le_total t d.t2 with h | h
  · rw [d.sg_pre z k (h1.trans h2) h, d.sg_pre z k h1 (h2.trans h)]
  · rcases le_total r d.t2 with h' | h'
    · rw [d.sg_pre z k h1 h', ← d.sg_pre z k d.at2 le_rfl]; exact key t h h3 _ le_rfl h
    · exact key t h h3 r h' h2
theorem sg_step {k : ℕ} (hk : k < 24) : sg d.Y k (d.σ (k + 1)) - sg d.Y k (d.σ k) = d.L := by
  have := d.sg_total g hk
  rw [z.1, z.2, add_zero, mul_zero, abs_nonpos_iff] at this; linarith
/-- Each signal rises by `L` in the turn. -/
theorem sg_all {k : ℕ} (hk : k < 24) : sg d.Y k d.t3 - sg d.Y k d.a = d.L := by
  have a1 := d.sg_step g z hk
  have a2 := d.sg_off z hk (d.σ_ge (by omega : k + 1 ≤ 25)) (d.σ_le (by omega)) le_rfl (Or.inr le_rfl)
  have a3 := d.sg_off z hk le_rfl (d.σ_ge (by omega : k ≤ 25)) (d.σ_le (by omega)) (Or.inl le_rfl)
  have a4 := d.sg_pre z k d.at2 le_rfl
  linarith

/-- The own signals are off, and the store changes only by the push of the sensor. -/
theorem quiet_step (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3)
    (hu : d.Out (upI (n.lev j)) r t) (hr : d.Out (rsI (n.lev j)) r t) :
    d.X (.s j) t ≤ d.X (.s j) r + max 0 (-E n d.X j r) ∧ E n d.X j r ≤ E n d.X j t ∧
    (d.Out (dnI (n.lev j)) r t → E n d.X j t ≤ E n d.X j r + max 0 (-E n d.X j r)) := by
  have a := d.R2 g h1 h2 h3 hu hr
  have b := d.s_up g h1 h2 h3 hr
  have c := d.E_ge g h1 h2 h3 hu hr
  have m := d.h.mono (.z j) r t (d.t20.trans h1) h2
  simp only [z.2, mul_zero, add_zero, sub_zero] at a b c
  exact ⟨by linarith, by linarith [c.1], fun hd => by linarith [c.2 hd]⟩

/-- From the start of the turn until the first own signal. -/
theorem quiet (h1 : d.a ≤ t) (h3 : t ≤ d.t3)
    (hu : t ≤ d.σ (upI (n.lev j))) (hr : t ≤ d.σ (rsI (n.lev j))) (hd : t ≤ d.σ (dnI (n.lev j))) :
    d.X (.s j) t ≤ Psi n d.X j d.a ∧ E n d.X j d.a ≤ E n d.X j t ∧
      E n d.X j t ≤ max 0 (E n d.X j d.a) := by
  have K30 := d.e_zero z
  have P : ∀ t, d.a ≤ t → t ≤ d.t2 → ∃ y, 0 ≤ y ∧ y ≤ max 0 (-E n d.X j d.a) ∧
      d.X (.s j) t = d.X (.s j) d.a + y ∧ E n d.X j t = E n d.X j d.a + y := fun t h1 h2 => by
    have p := d.pre g (j := j) h1 h2
    simp only [K30, mul_zero, add_zero, abs_nonpos_iff] at p
    exact ⟨_, sub_nonneg.2 (d.h.mono (.z j) _ _ d.ha h1), p.1, by linarith [p.2.1], by linarith [p.2.2]⟩
  have m0 := le_max_left 0 (E n d.X j d.a); have m1 := le_max_right 0 (E n d.X j d.a)
  have key : ∀ y, 0 ≤ y → y ≤ max 0 (-E n d.X j d.a) →
      y + max 0 (-(E n d.X j d.a + y)) ≤ max 0 (-E n d.X j d.a) := fun y y0 y1 => by
    rcases max_cases 0 (-(E n d.X j d.a + y)) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · linarith
    · linarith [le_max_right 0 (-E n d.X j d.a)]
  have key2 : E n d.X j d.a + max 0 (-E n d.X j d.a) ≤ max 0 (E n d.X j d.a) := by
    rcases max_cases 0 (-E n d.X j d.a) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> linarith
  rcases le_total t d.t2 with h | h
  · obtain ⟨y, y0, y1, ys, yE⟩ := P t h1 h
    unfold Psi; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨y, y0, y1, ys, yE⟩ := P d.t2 d.at2 le_rfl
    have q := d.quiet_step g z (j := j) le_rfl h h3 (Or.inl hu) (Or.inl hr)
    have q3 := q.2.2 (Or.inl hd)
    have k := key y y0 y1
    rw [yE] at q q3
    unfold Psi; exact ⟨by linarith [q.1], by linarith [q.2.1], by linarith⟩

/-- The write: both own intervals `up`, `dn`, while no read store is reset. -/
theorem cycle (ho : ∀ i, n.w j i ≠ 0 →
      d.Out (rsI (n.lev i)) (d.σ (upI (n.lev j))) (d.σ (upI (n.lev j) + 2)))
    (hs : d.Out (rsI (n.lev j)) (d.σ (upI (n.lev j))) (d.σ (upI (n.lev j) + 2))) :
    d.X (.s j) (d.σ (upI (n.lev j) + 2)) ≤ d.X (.s j) (d.σ (upI (n.lev j))) + n.b j * d.L ∧
    E n d.X j (d.σ (upI (n.lev j))) ≤ E n d.X j (d.σ (upI (n.lev j) + 2)) ∧
    (0 ≤ E n d.X j (d.σ (upI (n.lev j))) →
      E n d.X j (d.σ (upI (n.lev j) + 2)) ≤ max (E n d.X j (d.σ (upI (n.lev j)))) (n.b j * d.L)) := by
  obtain ⟨-, -, i3, i4, i5⟩ := intervals (j := j) (g.lev_lt j)
  have K30 := d.e_zero z
  have hb := g.b0 j
  have bL := mul_nonneg hb d.hL.le
  generalize hU : upI (n.lev j) = U at *
  have le1 := d.S.le U (by omega)
  have le2 := d.S.le (U + 1) (by omega)
  have a0 := d.σ_ge (by omega : U ≤ 25)
  have a2 := d.σ_le (by omega : U + 2 ≤ 25)
  have a00 := d.t20.trans a0
  have u := d.up_le g (j := j) (t := d.σ (U + 1)) (by rw [hU]; exact le1) (by rw [hU]) fun i hi => by
    rw [hU]; exact (ho i hi).sub le_rfl le2
  have r1 := d.R1 g (j := j) (a0.trans le1) le2 a2 fun i hi => (ho i hi).sub le1 le_rfl
  have s1 := d.s_up g (j := j) a0 (le1.trans le2) a2 hs
  have m := d.h.mono (.z j) _ _ a00 (le1.trans le2)
  have g1 := d.sg_off z i5 (a0.trans le1) le2 a2 (hs.sub le1 le_rfl)
  have g2 := d.sg_off z (by omega : U < 24) (a0.trans le1) le2 a2 (Or.inr le_rfl)
  have g3 := d.sg_step g z (by omega : U < 24)
  have g4 := d.sg_step g z (by omega : U + 1 < 24)
  have g5 := d.sg_off z (by omega : U + 1 < 24) a0 le1 (le2.trans a2) (Or.inl le_rfl)
  have g6 := d.sg_off z i5 a0 (le1.trans le2) a2 hs
  have eE := d.h.eE j a00 (le1.trans le2)
  have No := fun i => abs_le.1 (d.hN' (d.at2.trans a0) a2 i _ _ le_rfl (le1.trans le2) le_rfl)
  have N0 : ∀ i, d.N i (d.σ (U + 2)) - d.N i (d.σ U) = 0 := fun i => by
    have := No i; rw [z.2] at this; linarith [this.1, this.2]
  rw [hU] at u r1
  simp only [K30, z.2, mul_zero, add_zero] at u r1 s1
  rw [hU, i3, g6, N0] at eE
  simp only [N0, mul_zero, Finset.sum_const_zero] at eE
  rw [g1, g2] at r1
  have z0 := d.h.nonneg (.z j) _ a00
  have E1 : E n d.X j (d.σ U) ≤ d.X (.z j) (d.σ U) := by
    unfold E
    have : 0 ≤ ∑ i, n.w j i * d.X (.s i) (d.σ U) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (d.h.nonneg _ _ a00)
    linarith
  have ny : d.Y (.z j) (d.σ (U + 2)) - d.Y (.z j) (d.σ U) ≤ max 0 (n.b j * d.L - d.X (.z j) (d.σ U)) := by
    linarith
  have Ee : E n d.X j (d.σ (U + 2)) - E n d.X j (d.σ U) = d.Y (.z j) (d.σ (U + 2)) - d.Y (.z j) (d.σ U) := by
    have : sg d.Y U (d.σ (U + 2)) - sg d.Y U (d.σ U) = d.L := by linarith
    have : sg d.Y (U + 1) (d.σ (U + 2)) - sg d.Y (U + 1) (d.σ U) = d.L := by rw [← g5]; exact g4
    rw [eE, ‹sg d.Y U (d.σ (U + 2)) - sg d.Y U (d.σ U) = d.L›, this]; ring
  refine ⟨?_, by linarith, fun hE => ?_⟩
  · have := max_le bL (by linarith : n.b j * d.L - d.X (.z j) (d.σ U) ≤ n.b j * d.L)
    linarith
  · rcases le_total 0 (n.b j * d.L - d.X (.z j) (d.σ U)) with q | q
    · rw [max_eq_right q] at ny
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left q] at ny
      exact le_trans (by linarith) (le_max_left _ _)

end TB
end Orthant
