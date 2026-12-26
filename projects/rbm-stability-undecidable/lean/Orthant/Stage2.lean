import Orthant.Turn0

/-! # Stage 2: the stores (Section 4.3 of the paper) -/

namespace Orthant
open Set Sol Filter Topology
variable {ι : Type} [Fintype ι] {n : Net ℝ ι}

/-- Weight `1` for memory and `ω` for all other gates. -/
noncomputable def wt (n : Net ℝ ι) (j : ι) : ℝ := if n.lev j = 0 then 1 else n.om
/-- The potential `V` of equation (8). -/
noncomputable def VV (n : Net ℝ ι) (X : Crd ι → ℝ → ℝ) (t : ℝ) : ℝ := ∑ j, wt n j * Psi n X j t

/-- Tidy states. -/
structure Tidy (n : Net ℝ ι) (X : Crd ι → ℝ → ℝ) (t : ℝ) : Prop where
  E0 : ∀ j, 0 ≤ E n X j t
  s0 : ∀ j, n.lev j ≠ 0 → X (.s j) t = 0
  mem : ∀ j, n.lev j = 0 → X (.s j) t ≤ (2 * n.b j + 1) * (n.B * X .C1 t)

theorem Psi_nonneg {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) {t : ℝ} (ht : 0 ≤ t) (j : ι) : 0 ≤ Psi n X j t :=
  add_nonneg (h.nonneg _ _ ht) (le_max_left _ _)
theorem wt1 (g : n.Good) (j : ι) : 1 ≤ wt n j ∧ wt n j ≤ n.om := by
  have := g.om2; unfold wt; split_ifs <;> constructor <;> linarith

/-- If all signals rise by `S` and some store is never empty, then `V` falls by `S`. -/
theorem V_drop {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) (g : n.Good) {r t S : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (hS : 0 ≤ S)
    (hm : ∀ k < 24, ∀ u ∈ Icc r t, sg Y k r ≤ sg Y k u ∧ sg Y k u ≤ sg Y k t)
    (ha : ∀ k < 24, sg Y k t - sg Y k r = S) (i : ι) (hv : Y (.s i) t = Y (.s i) r) :
    VV n X t ≤ VV n X r - S := by
  classical
  have key : ∀ j, wt n j * (Psi n X j t - Psi n X j r) ≤
      n.om * ((n.lam + n.b j) * S) - if j = i then n.D * S else 0 := fun j => by
    obtain ⟨p1, p2⟩ := h.Psi_le g hr hrt j hm
    rw [ha _ (TB.rsI_lt (g.lev_lt j)), ha _ (TB.upI_lt (g.lev_lt j))] at p1
    rw [ha _ (TB.rsI_lt (g.lev_lt j))] at p2
    obtain ⟨w1, w2⟩ := wt1 g j
    have a0 : 0 ≤ (n.lam + n.b j) * S := mul_nonneg (by linarith [g.lam0, g.b0 j]) hS
    have a1 : 0 ≤ n.D * S := mul_nonneg g.D0.le hS
    split_ifs with hj
    · subst hj
      rw [hv] at p1
      have : Psi n X j t - Psi n X j r ≤ (n.lam + n.b j) * S - n.D * S := by linarith
      have q := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ wt n j)
      have q1 := mul_le_mul_of_nonneg_right w2 a0
      have q2 := mul_le_mul_of_nonneg_right w1 a1
      linarith
    · have : Psi n X j t - Psi n X j r ≤ (n.lam + n.b j) * S := by linarith
      have q := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ wt n j)
      have q1 := mul_le_mul_of_nonneg_right w2 a0
      linarith
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.mul_sum, ← Finset.sum_mul] at this
  change VV n X t - VV n X r ≤ n.om * (n.Lb * S) - n.D * S at this
  have D := mul_le_mul_of_nonneg_right g.D_ge hS
  have : 0 ≤ n.Q * S := mul_nonneg (by linarith [g.Q2]) hS
  have : 0 ≤ n.lam * S := mul_nonneg g.lam0.le hS
  linarith

namespace TB
variable (d : TB n) (g : n.Good) (z : d.τ = 0 ∧ d.ν = 0) {j : ι} {r t : ℝ}

/-- The store `j` is empty at some time in its own reset interval. -/
def Emp (d : TB n) (j : ι) : Prop :=
  ∃ u ∈ Icc (d.σ (rsI (n.lev j))) (d.σ (rsI (n.lev j) + 1)), d.X (.s j) u = 0

include z g

/-- If some store is not emptied, `V` falls by `L`. -/
theorem V_not_emp (h : Fl n d.X d.Y) (hj : ¬ d.Emp j) : VV n d.X d.t3 ≤ VV n d.X d.a - d.L := by
  have hr := rsI_lt (g.lev_lt j)
  have a1 := d.σ_ge (by omega : rsI (n.lev j) ≤ 25)
  have a2 := d.S.le (rsI (n.lev j)) (by omega)
  have a3 := d.σ_le (by omega : rsI (n.lev j) + 1 ≤ 25)
  have at3 := d.at2.trans d.C.h3
  refine V_drop h g d.ha at3 d.hL.le
    (fun k hk u hu => ⟨d.sg_mono0 g z hk le_rfl hu.1 hu.2, d.sg_mono0 g z hk hu.1 hu.2 le_rfl⟩)
    (fun k hk => d.sg_all g z hk) j ?_
  have h0 := h.v_le g le_rfl osc0 j d.ha d.at2
  have h1 := d.C.h2pre
  have hD := g.D0
  rw [z.1, z.2, add_zero, mul_zero] at h1
  have e0 : d.Y (.s j) d.t2 ≤ d.Y (.s j) d.a := by
    have := mul_nonneg (by linarith : 0 ≤ 25 * n.D) (sub_nonneg.2 h1)
    linarith
  have e1 := (d.s_out g (j := j) le_rfl a1 (a2.trans a3) (Or.inl le_rfl)).2
  have e2 := (d.s_out g (j := j) (a1.trans a2) a3 le_rfl (Or.inr le_rfl)).2
  rw [z.2, mul_zero] at e1 e2
  have e3 := h.flat (.s j) _ _ (d.t20.trans a1) a2 fun u hu =>
    lt_of_le_of_ne (h.nonneg _ _ (d.t20.trans (a1.trans hu.1))) fun e => hj ⟨u, hu, e.symm⟩
  have m := h.mono (.s j) _ _ d.ha at3
  linarith

/-- (1): memory is `0` between reset and write. -/
theorem mem_zero (hj : n.lev j = 0) (he : d.Emp j) (h1 : d.σ 3 ≤ t) (h2 : t ≤ d.σ 21) : d.X (.s j) t = 0 := by
  obtain ⟨u, hu, hz⟩ := he
  have e1 : upI (n.lev j) = 21 := by simp [hj, upI]
  have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
  have rd : ∀ i, n.w j i ≠ 0 → rsI (n.lev i) = 23 := fun i hi => by
    have := g.reads j i hi; simp [show n.lev i = 7 by omega, rsI]
  have o7 : ∀ r t, t ≤ d.σ 21 → ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t := fun r t h i hi => by
    rw [rd i hi]; exact Or.inl (h.trans (d.σ_mono (by norm_num) (by norm_num)))
  have s3 := d.σ_mono (by norm_num : 3 ≤ 21) (by norm_num)
  have q := d.rs_zero g (j := j) hu.1 hu.2 le_rfl (o7 _ _ (by rw [e2]; exact s3)) hz
  have T := (d.own_off g (j := j) (d.σ_ge (by norm_num : 3 ≤ 25)) h1 (h2.trans (d.σ_le (by norm_num)))
    (Or.inl (by rw [e1]; exact h2)) (Or.inr (by rw [e2])) (o7 _ _ h2)).2.1
  rw [e2] at q
  rw [z.2, mul_zero] at q T
  exact le_antisymm (by change d.X (.s j) (d.σ 3) ≤ 0 at q; linarith)
    (d.h.nonneg _ _ ((d.t20.trans (d.σ_ge (by norm_num : 3 ≤ 25))).trans h1))

/-- (2): the other gates are `0` after their reset. -/
theorem gate_zero (he : ∀ j, d.Emp j) (p : ℕ) (hp : p < 8) : ∀ j, n.lev j ≠ 0 → n.lev j ≤ p →
    ∀ t, d.σ (rsI (n.lev j) + 1) ≤ t → t ≤ d.t3 → d.X (.s j) t = 0 ∧ 0 ≤ E n d.X j t := by
  induction p with
  | zero => exact fun j h1 h2 => absurd (Nat.le_zero.1 h2) h1
  | succ p ih =>
    intro j hj hjp t h1 h2
    have IH := ih (by omega)
    obtain ⟨i1, i2, i3, i4, i5⟩ := intervals (j := j) (g.lev_lt j)
    have hur : upI (n.lev j) + 2 ≤ rsI (n.lev j) := by
      rcases up_ne_rs g j with h' | h'
      · exact h'.2.2
      · exact absurd h'.1 hj
    have rd : ∀ i, n.w j i ≠ 0 → (n.lev i = 0 ∧ n.lev j = 1) ∨ (1 ≤ n.lev i ∧ n.lev i < n.lev j) := fun i hi => by
      have := g.reads j i hi; omega
    have oR : ∀ i, n.w j i ≠ 0 → rsI (n.lev i) + 1 ≤ rsI (n.lev j) := fun i hi => by
      rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r1, r2]; decide
      · exact (order r1 r2 (g.lev_lt j)).2.2
    have out : ∀ r t, d.σ (rsI (n.lev j)) ≤ r → ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t := fun r t h i hi =>
      Or.inr ((d.σ_mono (oR i hi) (by omega)).trans h)
    have hle := d.S.le (rsI (n.lev j)) (by omega)
    have g2 := d.σ_ge (by omega : rsI (n.lev j) ≤ 25)
    have g3 := d.σ_le (by omega : rsI (n.lev j) + 1 ≤ 25)
    have h0 := d.t20.trans (g2.trans hle)
    obtain ⟨u, hu, hz⟩ := he j
    have S3 := d.rs_zero g (j := j) hu.1 hu.2 le_rfl (out _ _ hu.1) hz
    have si : ∀ i, n.w j i ≠ 0 → d.X (.s i) (d.σ (rsI (n.lev j) + 1)) = 0 := fun i hi => by
      rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · refine d.mem_zero g z r1 (he i) ?_ ?_ <;> rw [r2] <;> exact d.σ_mono (by decide) (by decide)
      · exact (IH i (by omega) (by omega) _ (d.σ_mono ((oR i hi).trans (Nat.le_succ _)) (by omega)) g3).1
    have E3 : 0 ≤ E n d.X j (d.σ (rsI (n.lev j) + 1)) := by
      unfold E
      rw [Finset.sum_eq_zero fun i _ => by
        by_cases hw : n.w j i = 0
        · simp [hw]
        · rw [si i hw, mul_zero], sub_zero]
      exact d.h.nonneg _ _ h0
    have T := d.own_off g (j := j) (g2.trans hle) h1 h2
      (Or.inr (d.σ_mono (by omega) (by omega))) (Or.inr le_rfl) (out _ _ hle)
    have T3 := T.2.2 (Or.inr (d.σ_mono (by omega) (by omega)))
    rw [z.2, mul_zero] at S3 T3
    have T2 := T.2.1
    rw [z.2, mul_zero] at T2
    rw [abs_nonpos_iff] at T3
    exact ⟨le_antisymm (by linarith) (d.h.nonneg _ _ (h0.trans h1)), by linarith⟩

/-- All gates are emptied: then `V` falls by `L` or the next cut is tidy. -/
theorem V_emp (h : Fl n d.X d.Y) (he : ∀ j, d.Emp j) (hn : d.L / 2 ≤ n.B * d.X .C1 d.t3) :
    (VV n d.X d.t3 ≤ VV n d.X d.a - d.L ∨ Tidy n d.X d.t3) ∧ (Tidy n d.X d.a → Tidy n d.X d.t3) := by
  have at3 := d.at2.trans d.C.h3
  have a30 := d.ha.trans at3
  have hw := g.wS0; have hL := d.hL; have hLb := g.Lb0
  have G := d.gate_zero g z he 7 (by norm_num)
  have G0 : ∀ j, n.lev j ≠ 0 → d.X (.s j) d.t3 = 0 ∧ 0 ≤ E n d.X j d.t3 := fun j hj =>
    G j hj (by have := g.lev_lt j; omega) _ (d.σ_le (by have := rsI_lt (g.lev_lt j); omega)) le_rfl
  have M0 : ∀ j, n.lev j = 0 → 0 ≤ E n d.X j d.t3 := fun j hj => by
    unfold E
    rw [Finset.sum_eq_zero fun i _ => by
      by_cases hw : n.w j i = 0
      · simp [hw]
      · rw [(G0 i (by have := g.reads j i hw; omega)).1, mul_zero], sub_zero]
    exact d.h.nonneg _ _ a30
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, if n.lev j = 0 then 0 else Psi n d.X j d.a := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (2 * (n.wS + 1)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ωε : n.om * ε = 1 + n.Lb := by rw [hε]; unfold Net.om; field_simp
  have wε : n.wS * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have Pj : ∀ j, 0 ≤ Psi n d.X j d.a := fun j => Psi_nonneg h d.ha j
  refine (?_ : (ε * d.L ≤ W → VV n d.X d.t3 ≤ VV n d.X d.a - d.L) ∧ (W < ε * d.L → Tidy n d.X d.t3)).elim
    fun hA hB => ⟨(le_or_gt (ε * d.L) W).elim (fun h => Or.inl (hA h)) fun h => Or.inr (hB h), fun hT => hB ?_⟩
  swap
  · have : W = 0 := by
      rw [hW]; refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rfl
      · unfold Psi; rw [hT.s0 j hj, max_eq_left (by linarith [hT.E0 j])]; ring
    rw [this]; positivity
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have key : ∀ j, wt n j * Psi n d.X j d.t3 ≤ wt n j * Psi n d.X j d.a + (n.lam + n.b j) * d.L
        - n.om * (if n.lev j = 0 then 0 else Psi n d.X j d.a) := fun j => by
      have a0 : 0 ≤ (n.lam + n.b j) * d.L := mul_nonneg (by linarith [g.lam0, g.b0 j]) hL.le
      unfold wt
      split_ifs with hj
      · obtain ⟨p1, p2⟩ := h.Psi_le g d.ha at3 j fun k hk u hu =>
          ⟨d.sg_mono0 g z hk le_rfl hu.1 hu.2, d.sg_mono0 g z hk hu.1 hu.2 le_rfl⟩
        rw [d.sg_all g z (rsI_lt (g.lev_lt j)), d.sg_all g z (upI_lt (g.lev_lt j))] at p1
        rw [d.sg_all g z (rsI_lt (g.lev_lt j))] at p2
        linarith
      · have : Psi n d.X j d.t3 = 0 := by
          unfold Psi; rw [(G0 j hj).1, max_eq_left (by linarith [(G0 j hj).2])]; ring
        rw [this]; linarith
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hW] at this
    change VV n d.X d.t3 ≤ VV n d.X d.a + n.Lb * d.L - _ at this
    have q := mul_le_mul_of_nonneg_left hc (by linarith [g.om2] : 0 ≤ n.om)
    rw [← mul_assoc, ωε] at q
    linarith
  · refine ⟨fun j => ?_, fun j hj => (G0 j hj).1, fun j hj => ?_⟩
    · by_cases hj : n.lev j = 0
      · exact M0 j hj
      · exact (G0 j hj).2
    have e1 : upI (n.lev j) = 21 := by simp [hj, upI]
    have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
    have e3 : dnI (n.lev j) = 22 := by simp [hj, dnI]
    have rd : ∀ i, n.w j i ≠ 0 → n.lev i = 7 := fun i hi => by have := g.reads j i hi; omega
    have s321 := d.σ_mono (by norm_num : 3 ≤ 21) (by norm_num)
    have s03 := d.at2.trans (d.σ_ge (by norm_num : 3 ≤ 25))
    have o7 : ∀ r t, t ≤ d.σ 23 → ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t := fun r t h i hi => by
      rw [show rsI (n.lev i) = 23 by simp [rd i hi, rsI]]; exact Or.inl h
    have E3 : -(n.wS * (ε * d.L)) ≤ E n d.X j (d.σ 3) := by
      have q := g.sum_w_le j (fun i => d.X (.s i) (d.σ 3)) (by positivity : 0 ≤ ε * d.L) fun i hi => by
        have hi7 := rd i hi
        have q := (d.quiet g z (j := i) s03 (d.σ_le (by norm_num))
          (d.σ_mono (by simp [hi7, upI]) (by simp [hi7, upI]))
          (d.σ_mono (by simp [hi7, rsI]) (by simp [hi7, rsI]))
          (d.σ_mono (by simp [hi7, dnI]) (by simp [hi7, dnI]))).1
        have q2 := Finset.single_le_sum (f := fun j => if n.lev j = 0 then 0 else Psi n d.X j d.a)
          (fun j _ => by split_ifs; exacts [le_rfl, Pj j]) (Finset.mem_univ i)
        beta_reduce at q2
        rw [if_neg (by rw [hi7]; norm_num), ← hW] at q2
        linarith
      have := d.h.nonneg (.z j) _ (d.ha.trans s03)
      unfold E; linarith
    have T := (d.own_off g (j := j) (d.σ_ge (by norm_num)) s321 (d.σ_le (by norm_num))
      (Or.inl (by rw [e1])) (Or.inr (by rw [e2])) (o7 _ _ (d.σ_mono (by norm_num) (by norm_num)))).2.2
      (Or.inl (by rw [e3]; exact d.σ_mono (by norm_num) (by norm_num)))
    rw [z.2, mul_zero, abs_nonpos_iff] at T
    have m21 := d.mem_zero g z hj (he j) s321 le_rfl
    have c := d.cycle g z (j := j) (fun i hi => o7 _ _ (by rw [e1]) i hi)
      (Or.inr (by rw [e1, e2]; exact s321))
    rw [e1, m21] at c
    have q := d.quiet_step g z (j := j) (d.σ_ge (by norm_num : 21 + 2 ≤ 25)) (d.σ_le (by norm_num)) le_rfl
      (Or.inr (by rw [e1]; exact d.σ_mono (by norm_num) (by norm_num)))
      (Or.inr (by rw [e2]; exact d.σ_mono (by norm_num) (by norm_num)))
    have w1 := mul_le_mul_of_nonneg_right wε hL.le
    have q2 : max 0 (-E n d.X j (d.σ (21 + 2))) ≤ 1 / 2 * d.L := max_le (by positivity) (by linarith [c.2.1])
    have hb := g.b0 j
    have := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 2 * n.b j + 1)
    linarith [q.1, c.1]

/-- From a tidy state all gates are emptied. -/
theorem tidy_emp (hT : Tidy n d.X d.a) (hL : n.B * d.X .C1 d.a = d.L) (j : ι) : d.Emp j := by
  have hDl : n.Q + 2 ≤ n.D - n.lam := by linarith [g.D_ge']
  have DL := mul_le_mul_of_nonneg_right hDl d.hL.le
  have bL := mul_le_mul_of_nonneg_right (g.b_le j) d.hL.le
  have bL0 := mul_nonneg (g.b0 j) d.hL.le
  have QL : n.Q * d.L = 2 * d.L + 2 * (n.bS * d.L) := by unfold Net.Q; ring
  have Lp := d.hL
  have P0 : Psi n d.X j d.a = d.X (.s j) d.a := by
    unfold Psi; rw [max_eq_left (by linarith [hT.E0 j])]; ring
  obtain ⟨i1, i2, i3, i4, i5⟩ := intervals (j := j) (g.lev_lt j)
  have hs : ∀ y, d.X (.s j) (d.σ (rsI (n.lev j))) ≤ y → y ≤ 2 * (n.b j * d.L) + d.L → _ := fun y h1 h2 => by
    have : d.X (.s j) (d.σ (rsI (n.lev j))) ≤ (n.D - n.lam) * (d.L - 26 * n.K2 * d.e) - 4 * n.K3 * d.ν := by
      rw [d.e_zero z, z.2]; simp only [mul_zero, sub_zero]; linarith
    exact this
  have aR := d.at2.trans (d.σ_ge (by omega : rsI (n.lev j) ≤ 25))
  have R3 := d.σ_le (by omega : rsI (n.lev j) ≤ 25)
  rcases up_ne_rs g j with ⟨h1, h2, h3⟩ | ⟨hj, h1, h2⟩
  · have hj : n.lev j ≠ 0 := by omega
    have rd : ∀ i, n.w j i ≠ 0 → (n.lev i = 0 ∧ n.lev j = 1) ∨ (1 ≤ n.lev i ∧ n.lev i < n.lev j) := fun i hi => by
      have := g.reads j i hi; omega
    refine d.rs_empty g (j := j) (fun i hi => Or.inr ?_) (hs (n.b j * d.L) ?_ (by linarith))
    · rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r1, r2]; exact d.σ_mono (by decide) (by decide)
      · exact d.σ_mono (order r1 r2 (g.lev_lt j)).2.2 (by omega)
    · have aU := d.at2.trans (d.σ_ge (by omega : upI (n.lev j) ≤ 25))
      have q := d.quiet g z (j := j) aU (d.σ_le (by omega)) le_rfl (d.σ_mono (by omega) (by omega))
        (d.σ_mono (by omega) (by omega))
      rw [P0, hT.s0 j hj] at q
      have c := d.cycle g z (j := j) (fun i hi => Or.inl (by
        rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [r1, r2]; exact d.σ_mono (by decide) (by decide)
        · exact d.σ_mono (order r1 r2 (g.lev_lt j)).2.1 (rsI_lt (g.lev_lt i)).le.step))
        (Or.inl (d.σ_mono h3 (by omega)))
      have q2 := (d.quiet_step g z (j := j) (d.σ_ge (by omega)) (d.σ_mono h3 (by omega)) R3
        (Or.inr (d.σ_mono (by omega) (by omega))) (Or.inl le_rfl)).1
      rw [max_eq_left (by linarith [hT.E0 j, q.2.1, c.2.1])] at q2
      linarith [q.1, c.1]
  · refine d.rs_empty g (j := j) (fun i hi => Or.inl ?_) (hs _ (?_ : _ ≤ (2 * n.b j + 1) * d.L) (by linarith))
    · have := g.reads j i hi
      rw [show rsI (n.lev i) = 23 by simp [show n.lev i = 7 by omega, rsI], h2]
      exact d.σ_mono (by norm_num) (by norm_num)
    · have q := (d.quiet g z (j := j) aR R3 (by rw [h1, h2]; exact d.σ_mono (by norm_num) (by norm_num))
        le_rfl (by rw [i3, h1, h2]; exact d.σ_mono (by norm_num) (by norm_num))).1
      rw [P0] at q
      have := hT.mem j hj
      rw [hL] at this
      linarith

end TB

/-- A turn from a cut with clean timers, as a bundle. -/
theorem Sol.mkTB {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) (g : n.Good) {s : ℝ} (hs : Cut X s) (hL : 0 < X .C1 s)
    (T0 : ∀ k, X (.T k) s = 0) :
    ∃ d : TB n, d.X = X ∧ d.Y = Y ∧ d.a = s ∧ d.L = n.B * X .C1 s ∧ d.τ = 0 ∧ d.ν = 0 ∧ d.t3 = nxt n X s := by
  have hB := g.B0
  obtain ⟨t1, t2, C, -, -⟩ := h.turn0 g hs hL
  have L0 : 0 < n.B * X .C1 s := by positivity
  obtain ⟨σ, S⟩ := h.sig_turn g hs.nn le_rfl le_rfl osc0 (by simp only [add_zero, mul_zero]; exact L0.le) C
    fun k => (T0 k).le
  exact ⟨⟨X, Y, _, s, _, 0, 0, t1, t2, _, σ, h, hs.nn, L0, le_rfl, le_rfl, osc0, C, S⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cont_E {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) (j : ι) : ContinuousOn (E n X j) (Ici 0) := by
  unfold E
  exact (h.contX _).sub (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h.contX _))
theorem cont_Psi {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) (j : ι) :
    ContinuousOn (Psi n X j) (Ici 0) :=
  (h.contX _).add (continuousOn_const.sup (cont_E h j).neg)

/-- Stage 2: late cuts are tidy. -/
theorem Net.Good.stage2 (g : n.Good) : Ev n fun X _ t => (∀ k, X (.T k) t = 0) ∧ Tidy n X t := by
  have hB := g.B0
  have hw := g.wS0
  refine g.stage1.step g ⟨3 * (Fintype.card ι * (n.om * (2 + n.wS))), by have := g.om2; positivity,
    fun X Y h r hr T0 t ht hlt => ?_⟩
  have clo : ∀ (f : ℝ → ℝ), ContinuousOn f (Ici 0) → IsClosed {s | Cut X s ∧ 0 ≤ f s} := fun f hf => by
    have : {s | Cut X s ∧ 0 ≤ f s} = {s | Cut X s} ∩ (Ici 0 ∩ f ⁻¹' Ici 0) := by
      ext s; exact ⟨fun ⟨a, b⟩ => ⟨a, a.nn, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
    rw [this]; exact h.closed_cut.inter (hf.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
  have tn : ∀ s, Cut X s → r ≤ s → 0 < X .C1 s →
      (VV n X (nxt n X s) ≤ VV n X s - n.B * X .C1 s ∨ Tidy n X (nxt n X s)) ∧
      (Tidy n X s → Tidy n X (nxt n X s)) := fun s hs hrs hL => by
    have hn := h.L_nxt g hs hL
    have hn' := mul_le_mul_of_nonneg_left hn hB.le
    obtain ⟨d, rfl, rfl, rfl, dL, z1, z2, d3⟩ := h.mkTB g hs hL (T0 s hs hrs)
    rw [← d3] at hn' ⊢
    rw [← dL]
    have hn'' : d.L / 2 ≤ n.B * d.X .C1 d.t3 := by rw [dL]; linarith
    by_cases he : ∀ j, d.Emp j
    · exact d.V_emp g ⟨z1, z2⟩ h he hn''
    · push Not at he
      obtain ⟨j, hj⟩ := he
      exact ⟨Or.inl (d.V_not_emp g ⟨z1, z2⟩ h hj), fun hT => absurd (d.tidy_emp g ⟨z1, z2⟩ hT dL.symm j) hj⟩
  have cV : ContinuousOn (VV n X) (Ici 0) := by
    unfold VV; exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (cont_Psi h j)
  refine h.stage g (r0 := r) (γ := 1) (Tidy n X) (VV n X) one_pos hr ?_
    (fun s hs _ => Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [(wt1 g j).1]) (Psi_nonneg h hs.nn j))
    (fun s hs _ _ => (cV s hs.nn).mono fun _ hu => hu.nn) (fun s hs _ hL hT => ?_)
    (fun s hs hrs hL hT => (tn s hs hrs hL).2 hT) (fun s hs hrs hL _ => ?_) (fun s hs hrs hL hT => ?_) t ht ?_
  · let f : ι → ℝ → ℝ := fun j s => if n.lev j = 0 then (2 * n.b j + 1) * (n.B * X .C1 s) - X (.s j) s
      else -X (.s j) s
    have hf : ∀ j, ContinuousOn (f j) (Ici 0) := fun j => by
      by_cases hj : n.lev j = 0
      · simp only [f, hj, if_true]
        exact (continuousOn_const.mul (continuousOn_const.mul (h.contX _))).sub (h.contX _)
      · simp only [f, hj, if_false]; exact (h.contX _).neg
    have : {s | Cut X s ∧ Tidy n X s} = {s | Cut X s} ∩
        ⋂ j, ({s | Cut X s ∧ 0 ≤ E n X j s} ∩ {s | Cut X s ∧ 0 ≤ f j s}) := by
      ext s
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
      refine ⟨fun ⟨a, T⟩ => ⟨a, fun j => ⟨⟨a, T.E0 j⟩, a, ?_⟩⟩, fun ⟨a, H⟩ => ⟨a, fun j => (H j).1.2,
        fun j hj => ?_, fun j hj => ?_⟩⟩
      · by_cases hj : n.lev j = 0
        · simp only [f, hj, if_true]; linarith [T.mem j hj]
        · simp only [f, hj, if_false]; linarith [T.s0 j hj]
      · have := (H j).2.2
        simp only [f, hj, if_false] at this
        exact le_antisymm (by linarith) (h.nonneg _ _ a.nn)
      · have := (H j).2.2
        simp only [f, hj, if_true] at this; linarith
    rw [this]
    exact h.closed_cut.inter (isClosed_iInter fun j => (clo _ (cont_E h j)).inter (clo _ (hf j)))
  · refine Finset.sum_eq_zero fun j _ => ?_
    have s0 : X (.s j) s = 0 := by
      by_cases hj : n.lev j = 0
      · have := hT.mem j hj
        rw [hL] at this
        exact le_antisymm (by linarith) (h.nonneg _ _ hs.nn)
      · exact hT.s0 j hj
    unfold Psi; rw [s0, max_eq_left (by linarith [hT.E0 j])]; ring
  · rw [one_mul]; exact (tn s hs hrs hL).1.symm
  · obtain ⟨i, hi⟩ : ∃ i, X (.s i) s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hT ⟨fun j => ?_, fun j _ => hcon j, fun j _ => by rw [hcon, hL]; linarith⟩
      unfold E; rw [Finset.sum_eq_zero fun i _ => by rw [hcon, mul_zero], sub_zero]
      exact h.nonneg _ _ hs.nn
    obtain ⟨ε, ε0, H⟩ := h.right_pos (.s i) hs.nn (lt_of_le_of_ne (h.nonneg _ _ hs.nn) (Ne.symm hi))
    refine ⟨ε, ε0, fun t ht h1 h2 => ?_⟩
    have S := h.SS_ge g hs ht h1.le
    rw [one_mul]
    exact V_drop h g hs.nn h1.le (by linarith [S.1])
      (fun k hk u hu => ⟨h.sg_le g hs (T0 s hs hrs) le_rfl hu.1 k hk, h.sg_le g hs (T0 s hs hrs) hu.1 hu.2 k hk⟩)
      (fun k hk => h.sg_cut hs.nn h1.le (T0 s hs hrs) (T0 t ht (hrs.trans h1.le)) k hk) i (H t h1.le h2)
  · have T0 := h.tot0 hr.nn
    have q : VV n X r ≤ ∑ _j : ι, n.om * (2 + n.wS) * tot X r := Finset.sum_le_sum fun j _ => by
      have w := wt1 g j
      have a1 := h.le_tot (.s j) hr.nn
      have a2 := g.sum_w_le j (fun i => X (.s i) r) T0 fun i _ => h.le_tot (.s i) hr.nn
      have a3 := h.nonneg (.z j) r hr.nn
      have a4 : max 0 (-E n X j r) ≤ (1 + n.wS) * tot X r :=
        max_le (by positivity) (by unfold E; linarith)
      have a5 : Psi n X j r ≤ (2 + n.wS) * tot X r := by unfold Psi; linarith
      calc wt n j * Psi n X j r ≤ n.om * ((2 + n.wS) * tot X r) :=
            mul_le_mul w.2 a5 (Psi_nonneg h hr.nn j) (by linarith [w.1])
        _ = _ := by ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at q
    rw [div_one]
    linarith

end Orthant
