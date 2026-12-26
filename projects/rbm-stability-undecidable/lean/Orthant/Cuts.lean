import Orthant.Turn
import Mathlib.Topology.Order.Monotone

/-! # Cuts of a fluid path (Section 4.1 of the paper) -/

namespace Orthant
open Set Sol Filter Topology
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y : Crd ι → ℝ → ℝ}

/-- A fluid path is a solution without noise. -/
abbrev Fl (n : Net ℝ ι) (X Y : Crd ι → ℝ → ℝ) : Prop := Sol n X Y fun _ _ => 0

theorem osc0 {a b : ℝ} : Osc (fun (_ : Crd ι) (_ : ℝ) => (0 : ℝ)) 0 a b := fun _ _ _ _ _ _ => by simp

/-- Sum of all coordinates. -/
def tot (X : Crd ι → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, X i t

/-- A cut is a time at which `C0` and `C2` vanish. -/
structure Cut (X : Crd ι → ℝ → ℝ) (t : ℝ) : Prop where
  nn : 0 ≤ t
  c0 : X .C0 t = 0
  c2 : X .C2 t = 0

namespace Sol
variable (h : Fl n X Y) (g : n.Good) {s t u v : ℝ}
include h

theorem closed_cut : IsClosed {t | Cut X t} := by
  have : {t | Cut X t} = (Ici 0 ∩ X .C0 ⁻¹' {0}) ∩ (Ici 0 ∩ X .C2 ⁻¹' {0}) := by
    ext t; constructor
    · intro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, a, c⟩
    · intro ⟨⟨a, b⟩, _, c⟩; exact ⟨a, b, c⟩
  rw [this]
  exact ((h.contX _).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton).inter
    ((h.contX _).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton)

theorem cwa (i : Crd ι) (hs : 0 ≤ s) : ContinuousWithinAt (X i) {t | Cut X t} s :=
  (h.contX i s hs).mono fun _ hu => hu.nn

theorem le_tot (i : Crd ι) (ht : 0 ≤ t) : X i t ≤ tot X t :=
  Finset.single_le_sum (f := fun i => X i t) (fun i _ => h.nonneg i t ht) (Finset.mem_univ i)
theorem tot0 (ht : 0 ≤ t) : 0 ≤ tot X t := Finset.sum_nonneg fun i _ => h.nonneg i t ht

include g

omit h g in
/-- Coordinates grow at most linearly. -/
theorem _root_.Orthant.Net.Good.growth (g : n.Good) : ∃ K, 0 ≤ K ∧ ∀ X Y, Fl n X Y → ∀ i s t, 0 ≤ s → s ≤ t →
    X i t ≤ X i s + K * (t - s) := by
  have hB := g.B0; have hD := g.D0; have hw := g.wS0; have hl := g.lam0; have hb := g.bS0
  have hφ := g.φS0; have hη := g.ηpos; have hM := MB_le g; have hBi := B_inv g; have hMc := g.Mc0
  have hy : 0 ≤ n.D * n.wS + n.lam + 2 * n.bS := by positivity
  obtain ⟨ks, hks⟩ : ∃ k, k = 25 * (n.D * n.wS + n.lam + 2 * n.bS) + 50 * n.D := ⟨_, rfl⟩
  have ks0 : 0 ≤ ks := by rw [hks]; positivity
  refine ⟨3 + n.B + n.Mc + ks + n.wS * ks + 50 * n.bS + 25 * n.lam + n.φS * (25 * n.D) + 25 * n.η,
    by positivity, fun X Y h i s t hs hst => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = t - s := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by linarith
  have a0 := h.h0_le g le_rfl osc0 hs hst
  have a1 := h.h1_le g le_rfl osc0 hs hst
  have a2 := h.h2_le g le_rfl osc0 hs hst
  have m2 := h.mono .C2 s t hs hst
  have ac := h.yc_le g le_rfl osc0 hs hst
  have m1 := h.mono .C1 s t hs hst
  rw [← hT] at a0 a1 a2 ⊢
  have p1 : 0 ≤ n.B * T := by positivity
  have p2 : 0 ≤ n.Mc * T := by positivity
  have p3 : 0 ≤ ks * T := by positivity
  have p4 : 0 ≤ n.wS * (ks * T) := by positivity
  have p5 : 0 ≤ n.bS * T := by positivity
  have p6 : 0 ≤ n.lam * T := by positivity
  have p7 : 0 ≤ n.φS * (25 * n.D * T) := by positivity
  have p8 : 0 ≤ n.η * T := by positivity
  have p9 : 0 ≤ n.D * T := by positivity
  have sa : ∀ k, |sg Y k t - sg Y k s| ≤ 25 * T := fun k =>
    (h.sg_abs g le_rfl osc0 k hs hst).trans (by linarith)
  have Mc2 : n.Mc * (Y .C2 t - Y .C2 s) ≤ n.Mc * T := mul_le_mul_of_nonneg_left (by linarith) hMc
  have su : ∀ j, X (.s j) t - X (.s j) s ≤ ks * T := fun j => by
    have e1 := h.es j hs hst
    have e2 := h.y_le g le_rfl osc0 j hs hst
    have e3 := h.v_le g le_rfl osc0 j hs hst
    have e4 := mul_le_mul_of_nonneg_left (abs_le.1 (sa (rsI (n.lev j)))).1 hD.le
    have e5 : (n.D * n.wS + n.lam + 2 * n.b j) * (Y .C2 t - Y .C2 s) ≤
        (n.D * n.wS + n.lam + 2 * n.bS) * T := by
      have := g.b_le j; have := g.b0 j
      exact mul_le_mul (by linarith) (by linarith) (by linarith) hy
    have e6 := mul_le_mul_of_nonneg_left (by linarith : Y .C2 t - Y .C2 s ≤ T) hD.le
    rw [hks]; linarith
  have sl : ∀ j, -(25 * n.D * T) ≤ X (.s j) t - X (.s j) s := fun j => by
    have e1 := h.s_ge g le_rfl osc0 j hs hst
    have e6 := mul_le_mul_of_nonneg_left (by linarith : Y .C2 t - Y .C2 s ≤ T) hD.le
    linarith
  cases i with
  | C0 =>
    have := h.eC0 hs hst
    have := mul_le_mul_of_nonneg_left (by linarith : Y .C1 t - Y .C1 s ≤ T) (by linarith : 0 ≤ 1 + n.B)
    linarith
  | C1 =>
    have := h.eC1 hs hst
    have mc := h.mono .c s t hs hst
    have e1 : (1 + 1 / (2 * n.B)) * (Y .C2 t - Y .C2 s) ≤ 2 * T :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have e2 : n.M / n.B * (Y .c t - Y .c s) ≤ 1 * (Y .c t - Y .c s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  | C2 => have := h.eC2 hs hst; linarith
  | T k =>
    have e1 := h.eT k hs hst
    have e2 := h.q_le g le_rfl osc0 (k + 1) hs hst
    rw [q_succ, q_succ] at e2
    have hk : ((k : ℕ) : ℝ) + 1 ≤ 25 := by have := k.2; exact_mod_cast (by omega : (k : ℕ) + 1 ≤ 25)
    have e3 : ((k : ℕ) + 1) / 25 * n.B * (Y .C1 t - Y .C1 s) ≤ n.B * T := by
      refine mul_le_mul ?_ (by linarith) (by linarith) hB.le
      have : ((k : ℕ) + 1 : ℝ) / 25 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hk
      nlinarith
    linarith
  | s j => linarith [su j]
  | z j =>
    have e1 := h.ez j hs hst
    have e2 := h.y_le g le_rfl osc0 j hs hst
    have e3 := g.sum_w_le j (fun i => (X (.s i) t - X (.s i) s) - (0 - 0)) p3 fun i _ => by linarith [su i]
    have e4 := mul_le_mul_of_nonneg_left (abs_le.1 (sa (rsI (n.lev j)))).1 hl.le
    have e6 := mul_le_mul_of_nonneg_left (abs_le.1 (sa (upI (n.lev j)))).1 (g.b0 j)
    have e7 := mul_le_mul_of_nonneg_left (abs_le.1 (sa (dnI (n.lev j)))).2 (g.b0 j)
    have e8 := mul_le_mul_of_nonneg_right (g.b_le j) T0
    have e5 : (n.D * n.wS + n.lam + 2 * n.b j) * (Y .C2 t - Y .C2 s) ≤
        (n.D * n.wS + n.lam + 2 * n.bS) * T := by
      have := g.b_le j; have := g.b0 j
      exact mul_le_mul (by linarith) (by linarith) (by linarith) hy
    have e9 : ks * T = 25 * ((n.D * n.wS + n.lam + 2 * n.bS) * T) + 50 * (n.D * T) := by rw [hks]; ring
    linarith
  | c =>
    have e1 := h.ec hs hst
    have e3 := g.phi_le (x := fun _ => 0) (y := fun j => (X (.s j) t - X (.s j) s) - (0 - 0))
      (κ := 25 * n.D * T) fun j _ => by linarith [sl j]
    have e4 := mul_le_mul_of_nonneg_left (abs_le.1 (sa (rsI 7))).1 hη.le
    have z : n.phi (fun _ => 0) = 0 := by simp [Net.phi]
    rw [z] at e3
    unfold Net.phi at e3
    linarith

theorem yc_const (hs : 0 ≤ s) (hst : s ≤ t) (hc : Y .C2 t = Y .C2 s) : Y .c t = Y .c s := by
  have h1 := h.yc_le g le_rfl osc0 hs hst
  have h2 := h.mono .c s t hs hst
  rw [hc] at h1
  linarith

/-- Step (0): from a zero of `C0` to a common zero of `C0` and `C1`. -/
theorem step0 (hu : 0 ≤ u) (h0 : X .C0 u = 0) : ∃ v, u ≤ v ∧ v ≤ u + X .C1 u ∧ X .C0 v = 0 ∧ X .C1 v = 0 ∧
    ∀ w, u ≤ w → w ≤ v → Y .C1 w = Y .C1 u := by
  have hc := h.nonneg .C1 u hu
  obtain ⟨v, hv, z, c⟩ := (h.refl .C1).exists_first_zero hu (by linarith : u ≤ u + X .C1 u) fun pos => by
    have flat : ∀ w ∈ Icc u (u + X .C1 u), Y .C1 w = Y .C1 u := fun w hw =>
      h.flat .C1 u w hu hw.1 fun x hx => pos x ⟨hx.1, hx.2.trans hw.2⟩
    have p := h.phase0 g le_rfl le_rfl osc0 hu (by linarith : u ≤ u + X .C1 u) h0.le flat
    have m := h.mono .C2 u _ hu (by linarith : u ≤ u + X .C1 u)
    have e2 : Y .C2 (u + X .C1 u) = Y .C2 u := by linarith [p.2]
    have e3 := h.yc_const g hu (by linarith : u ≤ u + X .C1 u) e2
    have := h.eC1 hu (by linarith : u ≤ u + X .C1 u)
    rw [e2, e3, flat _ ⟨by linarith, le_rfl⟩] at this
    linarith
  refine ⟨v, hv.1, hv.2, ?_, z, c⟩
  refine (h.refl .C0).zero_of_anti hu hv.1 h0 fun w hw => ?_
  simp only [Net.drift, Net.row]
  rw [c v hv.1 le_rfl, c w hw.1 hw.2]
  linarith [hw.2]

/-- Step (1): from a zero of `C1` to a common zero of `C1` and `C2`. -/
theorem step1 (hu : 0 ≤ u) (h0 : X .C1 u = 0) : ∃ v, u ≤ v ∧ v ≤ u + X .C2 u ∧ X .C1 v = 0 ∧ X .C2 v = 0 := by
  have hc := h.nonneg .C2 u hu
  obtain ⟨v, hv, z, c⟩ := (h.refl .C2).exists_first_zero hu (by linarith : u ≤ u + X .C2 u) fun pos => by
    have flat : ∀ w ∈ Icc u (u + X .C2 u), Y .C2 w = Y .C2 u := fun w hw =>
      h.flat .C2 u w hu hw.1 fun x hx => pos x ⟨hx.1, hx.2.trans hw.2⟩
    have p := h.phase1 g le_rfl osc0 hu (by linarith : u ≤ u + X .C2 u) h0 flat
    have := h.eC2 hu (by linarith : u ≤ u + X .C2 u)
    rw [flat _ ⟨by linarith, le_rfl⟩] at this
    linarith [p.2]
  refine ⟨v, hv.1, hv.2, ?_, z⟩
  refine (h.refl .C1).zero_of_anti hu hv.1 h0 fun w hw => ?_
  have e1 : Y .C2 v = Y .C2 w := by rw [c v hv.1 le_rfl, c w hw.1 hw.2]
  have e2 := h.yc_const g (hu.trans hw.1) hw.2 e1
  simp only [Net.drift, Net.row]
  rw [e1, e2]
  linarith [hw.2]

/-- Step (2): from a zero of `C2` to a cut. -/
theorem step2 (hu : 0 ≤ u) (h0 : X .C2 u = 0) : ∃ v, u ≤ v ∧ v ≤ u + X .C0 u ∧ Cut X v := by
  have hc := h.nonneg .C0 u hu
  obtain ⟨v, hv, z, c⟩ := (h.refl .C0).exists_first_zero hu (by linarith : u ≤ u + X .C0 u) fun pos => by
    have flat : ∀ w ∈ Icc u (u + X .C0 u), Y .C0 w = Y .C0 u := fun w hw =>
      h.flat .C0 u w hu hw.1 fun x hx => pos x ⟨hx.1, hx.2.trans hw.2⟩
    have p := h.phase2 g le_rfl osc0 hu (by linarith : u ≤ u + X .C0 u) h0 flat
    have m := h.mono .C1 u _ hu (by linarith : u ≤ u + X .C0 u)
    have e2 : Y .C1 (u + X .C0 u) = Y .C1 u := by linarith [p.2.1]
    have := h.eC0 hu (by linarith : u ≤ u + X .C0 u)
    rw [flat _ ⟨by linarith, le_rfl⟩, e2] at this
    linarith
  have p := h.phase2 g le_rfl osc0 hu hv.1 h0 fun w hw => c w hw.1 hw.2
  exact ⟨v, hv.1, hv.2, hu.trans hv.1, z, le_antisymm (by linarith [p.2.2]) (h.nonneg _ _ (hu.trans hv.1))⟩

omit h g in
/-- Lemma 4.2(a): cuts are close to each time. -/
theorem _root_.Orthant.Net.Good.cut_near (g : n.Good) : ∃ K, 0 ≤ K ∧ ∀ X Y, Fl n X Y → ∀ s, 0 ≤ s →
    ∃ t, Cut X t ∧ s ≤ t ∧ t ≤ s + K * (X .C0 s + X .C1 s + X .C2 s) := by
  obtain ⟨K, hK, G⟩ := g.growth
  refine ⟨(1 + 3 * K + 1) ^ 4, by positivity, fun X Y h s hs => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = X .C0 s + X .C1 s + X .C2 s := ⟨_, rfl⟩
  have m0 := h.nonneg .C0 s hs; have m1 := h.nonneg .C1 s hs; have m2 := h.nonneg .C2 s hs
  rw [← hm]
  obtain ⟨k, hk⟩ : ∃ k, k = 1 + 3 * K + 1 := ⟨_, rfl⟩
  have k2 : 2 ≤ k := by rw [hk]; linarith
  rw [← hk]
  have hm0 : 0 ≤ m := by linarith
  have gr : ∀ u, s ≤ u → ∀ i, i = .C0 ∨ i = .C1 ∨ i = .C2 → X i u ≤ m + K * (u - s) := fun u hu i hi => by
    have := G X Y h i s u hs hu
    rcases hi with rfl | rfl | rfl <;> linarith
  -- one step enlarges `u - s ≤ a` to `v - s ≤ m + k a`
  have kk : ∀ u v a, s ≤ u → u ≤ s + a → v ≤ u + (m + K * (u - s)) → v ≤ s + (m + (k - 1) * a) := fun u v a h1 h2 h3 => by
    have : K * (u - s) ≤ K * a := mul_le_mul_of_nonneg_left (by linarith) hK
    have : 0 ≤ K * a := mul_nonneg hK (by linarith)
    rw [hk]; linarith
  have start : ∃ u, s ≤ u ∧ u ≤ s + m ∧ (X .C0 u = 0 ∨ X .C1 u = 0 ∨ X .C2 u = 0) := by
    by_contra hcon
    push Not at hcon
    have hst : s ≤ s + m := by linarith
    have pos : ∀ i, i = .C0 ∨ i = .C1 ∨ i = .C2 → Y i (s + m) = Y i s := fun i hi =>
      h.flat i s _ hs hst fun u hu => lt_of_le_of_ne (h.nonneg _ _ (hs.trans hu.1)) (by
        have := hcon u hu.1 hu.2
        rcases hi with rfl | rfl | rfl
        exacts [this.1.symm, this.2.1.symm, this.2.2.symm])
    have e := h.eC0 hs hst
    rw [pos .C0 (by simp), pos .C1 (by simp)] at e
    have := (hcon (s + m) hst le_rfl).1
    have := h.nonneg .C0 (s + m) (hs.trans hst)
    have : X .C0 (s + m) = 0 := by linarith
    exact (hcon (s + m) hst le_rfl).1 this
  have fin2 : ∀ u a, s ≤ u → u ≤ s + a → X .C2 u = 0 → ∃ t, Cut X t ∧ s ≤ t ∧ t ≤ s + (m + (k - 1) * a) :=
    fun u a h1 h2 h3 => by
      obtain ⟨v, a1, a2, a3⟩ := h.step2 g (hs.trans h1) h3
      exact ⟨v, a3, h1.trans a1, kk u v a h1 h2 (a2.trans (by linarith [gr u h1 .C0 (by simp)]))⟩
  have fin1 : ∀ u a, s ≤ u → u ≤ s + a → X .C1 u = 0 → ∃ t, Cut X t ∧ s ≤ t ∧
      t ≤ s + (m + (k - 1) * (m + (k - 1) * a)) := fun u a h1 h2 h3 => by
    obtain ⟨v, a1, a2, _, a3⟩ := h.step1 g (hs.trans h1) h3
    exact fin2 v _ (h1.trans a1) (kk u v a h1 h2 (a2.trans (by linarith [gr u h1 .C2 (by simp)]))) a3
  have fin0 : ∀ u a, s ≤ u → u ≤ s + a → X .C0 u = 0 → ∃ t, Cut X t ∧ s ≤ t ∧
      t ≤ s + (m + (k - 1) * (m + (k - 1) * (m + (k - 1) * a))) := fun u a h1 h2 h3 => by
    obtain ⟨v, a1, a2, _, a3, _⟩ := h.step0 g (hs.trans h1) h3
    exact fin1 v _ (h1.trans a1) (kk u v a h1 h2 (a2.trans (by linarith [gr u h1 .C1 (by simp)]))) a3
  have b1 : ∀ a c, a ≤ c * m → m + (k - 1) * a ≤ (1 + (k - 1) * c) * m := fun a c hac => by
    have := mul_le_mul_of_nonneg_left hac (by linarith : 0 ≤ k - 1); linarith
  have c1 := b1 m 1 (by linarith)
  have c2 := b1 _ _ c1
  have c3 := b1 _ _ c2
  have p : ∀ c, c ≤ k ^ 4 → c * m ≤ k ^ 4 * m := fun c hc => mul_le_mul_of_nonneg_right hc hm0
  have k1 : 1 ≤ k ^ 2 := by nlinarith
  have k3 : k ≤ k ^ 2 := by nlinarith
  have k4 : k ^ 2 ≤ k ^ 4 := by nlinarith
  have k5 : k ^ 3 ≤ k ^ 4 := by
    have : 0 ≤ k ^ 3 := by positivity
    nlinarith
  obtain ⟨u, u1, u2, u3 | u3 | u3⟩ := start
  · obtain ⟨t, t1, t2, t3⟩ := fin0 u m u1 u2 u3
    exact ⟨t, t1, t2, by linarith [p (1 + (k - 1) * (1 + (k - 1) * (1 + (k - 1) * 1))) (by nlinarith)]⟩
  · obtain ⟨t, t1, t2, t3⟩ := fin1 u m u1 u2 u3
    exact ⟨t, t1, t2, by linarith [p (1 + (k - 1) * (1 + (k - 1) * 1)) (by nlinarith)]⟩
  · obtain ⟨t, t1, t2, t3⟩ := fin2 u m u1 u2 u3
    exact ⟨t, t1, t2, by linarith [p (1 + (k - 1) * 1) (by nlinarith)]⟩

end Sol
end Orthant
