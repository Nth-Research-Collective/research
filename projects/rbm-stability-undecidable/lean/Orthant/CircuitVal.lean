import Orthant.Circuit

/-! # Values of the gates (Lemma 5.2) and mortality (Proposition 5.3 of the paper) -/

namespace Orthant
open Set
variable {St Br Rg : Type} [Fintype St] [Fintype Br] [Fintype Rg] [DecidableEq St] [DecidableEq Br] [DecidableEq Rg]
  {m : AM ℝ St Br Rg} {A th : ℝ}

/-- A `δ`-run with `N` terms. -/
def AM.DRun (m : AM ℝ St Br Rg) (δ : ℝ) (N : ℕ) : Prop :=
  ∃ (β : ℕ → Br) (u : ℕ → Rg → ℝ), (∀ k i, 0 ≤ u k i) ∧
    (∀ k < N, ∀ i, m.lo (β k) i - δ ≤ u k i ∧ u k i ≤ m.hi (β k) i + δ) ∧
    ∀ k, k + 1 < N → m.src (β (k + 1)) = m.tgt (β k) ∧
      ∀ i, u (k + 1) i = max 0 (m.a (β k) i * u k i + m.c (β k) i)

namespace Fits
variable (f : Fits m A th) {L : ℝ} (hL : 0 < L) {x : Gate St Br Rg → ℝ} (hx : ∀ j, 0 ≤ x j)
include f

/-- `υ_β` for the memory `x`. -/
noncomputable def _root_.Orthant.AM.U (m : AM ℝ St Br Rg) (A th L : ℝ) (x : Gate St Br Rg → ℝ) (β : Br) : ℝ :=
  m.ups ((m.net A th).val L x) β

theorem vg (L : ℝ) (x : Gate St Br Rg → ℝ) (j : Gate St Br Rg) (hj : j.lev ≠ 0) :
    (m.net A th).val L x j = max 0 (m.bb A th j * L - m.W A th ((m.net A th).val L x) j) := by
  rw [f.good.val_gate L x j hj, sum_w]; rfl

include hL hx
theorem v_bar_hat (σ : St) (y : En Rg) :
    (m.net A th).val L x (.hat σ y) = min (x (.mem σ y)) (4 * L) ∧
    (m.net A th).val L x (.bar σ y) = 4 * L - (m.net A th).val L x (.hat σ y) ∧
    0 ≤ (m.net A th).val L x (.hat σ y) ∧ (m.net A th).val L x (.hat σ y) ≤ 4 * L := by
  have e1 := f.vg L x (.bar σ y) (by simp [Gate.lev])
  have e2 := f.vg L x (.hat σ y) (by simp [Gate.lev])
  have e0 : (m.net A th).val L x (.mem σ y) = x (.mem σ y) := Net.val_mem L x _ rfl
  simp only [AM.W, AM.bb, e0] at e1 e2
  have h0 := hx (.mem σ y)
  rcases le_total (x (.mem σ y)) (4 * L) with h | h
  · rw [max_eq_right (by linarith)] at e1
    rw [e1, max_eq_right (by linarith)] at e2
    rw [min_eq_left h, e2, e1]; refine ⟨by ring, by ring, by linarith, by linarith⟩
  · rw [max_eq_left (by linarith)] at e1
    rw [e1, max_eq_right (by linarith)] at e2
    rw [min_eq_right h, e2, e1]; refine ⟨by ring, by ring, by linarith, by linarith⟩

/-- The values of all gates that belong to a branch, in terms of the token `(l, r, e)` of its source. -/
theorem v_branch (β : Br) (l e : ℝ) (r : Rg → ℝ)
    (hl : l = (m.net A th).val L x (.hat (m.src β) .l)) (he : e = (m.net A th).val L x (.hat (m.src β) .e))
    (hr : ∀ i, r i = (m.net A th).val L x (.hat (m.src β) (.r i))) :
    m.U A th L x β = e + max 0 (1 / 2 * L - l) + max 0 (l - 2 * L)
      + ∑ i, (max 0 (m.lo β i * l - r i) + max 0 (r i - m.hi β i * l)) ∧
    ∃ p p' ka, p = max 0 (3 * th * L - m.U A th L x β) ∧ p' = max 0 (2 * th * L - m.U A th L x β) ∧
      ka = max 0 (th * L - p) ∧
      (m.net A th).val L x (.o β .l) = max 0 (A * l - m.chi A th * ka) ∧
      (∀ i, (m.net A th).val L x (.o β (.r i)) = max 0 (A * (m.a β i * r i + m.c β i * l) - m.chi A th * ka)) ∧
      (m.net A th).val L x (.o β .e) = max 0 (m.mu A * (p - 2 * p')) := by
  have B := fun y => f.v_bar_hat hL hx (m.src β) y
  have b1 := (B .l).2.1; have b2 := fun i => (B (.r i)).2.1
  rw [← hl] at b1
  simp only [← hr] at b2
  have g1 := f.vg L x (.loL (m.src β)) (by simp [Gate.lev])
  have g2 := f.vg L x (.hiL (m.src β)) (by simp [Gate.lev])
  have g3 := fun i => f.vg L x (.loR β i) (by simp [Gate.lev])
  have g4 := fun i => f.vg L x (.hiR β i) (by simp [Gate.lev])
  have g5 := f.vg L x (.p β) (by simp [Gate.lev])
  have g6 := f.vg L x (.p' β) (by simp [Gate.lev])
  have g7 := f.vg L x (.ka β) (by simp [Gate.lev])
  have g8 := f.vg L x (.pb β) (by simp [Gate.lev])
  have g9 := f.vg L x (.o β .l) (by simp [Gate.lev])
  have g10 := fun i => f.vg L x (.o β (.r i)) (by simp [Gate.lev])
  have g11 := f.vg L x (.o β .e) (by simp [Gate.lev])
  simp only [AM.W, AM.bb, ← hl, ← hr, b1, b2] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have U0 : 0 ≤ m.ups ((m.net A th).val L x) β :=
    f.W_nonneg ((m.net A th).val L x) (fun j => f.good.val_nonneg L x hx j) (.p β)
  refine ⟨?_, _, _, _, g5, g6, g7, ?_, fun i => ?_, ?_⟩
  · unfold AM.U AM.ups
    rw [← he, g1, g2]
    simp only [g3, g4]
    congr 1
    · congr 2; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 2 <;> ring
  · rw [g9]; congr 1; ring
  · rw [g10 i]; congr 1
    have : m.c β i = max (m.c β i) 0 - max (-m.c β i) 0 := by
      rcases le_total 0 (m.c β i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    linear_combination (-(A * l)) * this
  · have : (m.net A th).val L x (.p β) ≤ 3 * th * L := by
      rw [g5]; have := f.th0; exact max_le (by positivity) (by linarith)
    rw [max_eq_right (by linarith)] at g8
    rw [g11, g8]; congr 1; ring

theorem U_parts (β : Br) (l e : ℝ) (r : Rg → ℝ)
    (hl : l = (m.net A th).val L x (.hat (m.src β) .l)) (he : e = (m.net A th).val L x (.hat (m.src β) .e))
    (hr : ∀ i, r i = (m.net A th).val L x (.hat (m.src β) (.r i))) :
    e ≤ m.U A th L x β ∧ 1 / 2 * L - l ≤ m.U A th L x β ∧ l - 2 * L ≤ m.U A th L x β ∧
    (∀ i, m.lo β i * l - r i ≤ m.U A th L x β ∧ r i - m.hi β i * l ≤ m.U A th L x β) ∧ 0 ≤ m.U A th L x β := by
  have e0 : 0 ≤ e := by rw [he]; exact (f.v_bar_hat hL hx _ _).2.2.1
  obtain ⟨H, -⟩ := f.v_branch hL hx β l e r hl he hr
  have nn : ∀ i, 0 ≤ max 0 (m.lo β i * l - r i) + max 0 (r i - m.hi β i * l) := fun i =>
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  have s0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => nn i
  have a1 := le_max_left 0 (1 / 2 * L - l); have a2 := le_max_right 0 (1 / 2 * L - l)
  have a3 := le_max_left 0 (l - 2 * L); have a4 := le_max_right 0 (l - 2 * L)
  refine ⟨by linarith, by linarith, by linarith, fun i => ?_, by linarith⟩
  have := Finset.single_le_sum (f := fun i => max 0 (m.lo β i * l - r i) + max 0 (r i - m.hi β i * l))
    (fun i _ => nn i) (Finset.mem_univ i)
  beta_reduce at this
  have b1 := le_max_left 0 (m.lo β i * l - r i); have b2 := le_max_right 0 (m.lo β i * l - r i)
  have b3 := le_max_left 0 (r i - m.hi β i * l); have b4 := le_max_right 0 (r i - m.hi β i * l)
  constructor <;> linarith

/-- Lemma 5.2(a). -/
theorem out_a (β : Br) (hU : m.U A th L x β ≤ 2 * th * L) :
    (m.net A th).val L x (.o β .l) = A * (m.net A th).val L x (.hat (m.src β) .l) ∧
    (∀ i, (m.net A th).val L x (.o β (.r i)) = A * max 0 (m.a β i * (m.net A th).val L x (.hat (m.src β) (.r i))
      + m.c β i * (m.net A th).val L x (.hat (m.src β) .l))) ∧
    (m.net A th).val L x (.o β .e) = m.mu A * max 0 (m.U A th L x β - th * L) := by
  obtain ⟨-, p, p', ka, h1, h2, h3, h4, h5, h6⟩ := f.v_branch hL hx β _ _ _ rfl rfl fun i => rfl
  have t0 := mul_pos f.th0 hL
  have A0 : 0 ≤ A := by linarith [f.A2]
  have hl := (f.v_bar_hat hL hx (m.src β) .l).2.2.1
  rw [max_eq_right (by linarith)] at h1 h2
  rw [h1, max_eq_left (by linarith)] at h3
  rw [h3, mul_zero] at h4 h5
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [h4, sub_zero, max_eq_right (mul_nonneg A0 hl)]
  · rw [h5 i, sub_zero, mul_max_of_nonneg _ _ A0, mul_zero]
  · rw [h6, h1, h2, mul_max_of_nonneg _ _ (by linarith [f.mu0]), mul_zero]; congr 1; ring

theorem AL (β : Br) (i : Rg) : 
    A * (m.a β i * (m.net A th).val L x (.hat (m.src β) (.r i)) + m.c β i * (m.net A th).val L x (.hat (m.src β) .l))
      ≤ 4 * A * m.g * L ∧ A * (m.net A th).val L x (.hat (m.src β) .l) ≤ 4 * A * m.g * L := by
  have A0 : 0 ≤ A := by linarith [f.A2]
  have hl := (f.v_bar_hat hL hx (m.src β) .l).2.2
  have hr := (f.v_bar_hat hL hx (m.src β) (.r i)).2.2
  have g1 := f.g1; have gg := f.g_ge β i
  have a0 := (f.a0 β i).le
  have c1 := le_abs_self (m.c β i)
  have e1 := mul_le_mul_of_nonneg_left hr.2 a0
  have e2 : m.c β i * (m.net A th).val L x (.hat (m.src β) .l) ≤ |m.c β i| * (4 * L) :=
    mul_le_mul c1 hl.2 hl.1 (abs_nonneg _)
  have e3 := mul_le_mul_of_nonneg_right gg (by positivity : 0 ≤ 4 * L)
  have e4 := mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ 4 * L)
  constructor
  · have := mul_le_mul_of_nonneg_left (by linarith : m.a β i * (m.net A th).val L x (.hat (m.src β) (.r i))
      + m.c β i * (m.net A th).val L x (.hat (m.src β) .l) ≤ m.g * (4 * L)) A0
    linarith
  · have := mul_le_mul_of_nonneg_left (by linarith : (m.net A th).val L x (.hat (m.src β) .l) ≤ m.g * (4 * L)) A0
    linarith

theorem AL' (β : Br) : A * (m.net A th).val L x (.hat (m.src β) .l) ≤ 4 * A * m.g * L := by
  have A0 : 0 ≤ A := by linarith [f.A2]
  have hl := (f.v_bar_hat hL hx (m.src β) .l).2.2
  have e4 := mul_le_mul_of_nonneg_right f.g1 (by positivity : 0 ≤ 4 * L)
  have := mul_le_mul_of_nonneg_left (by linarith : (m.net A th).val L x (.hat (m.src β) .l) ≤ m.g * (4 * L)) A0
  linarith

/-- Lemma 5.2(b). -/
theorem out_b (β : Br) (hU : 3 * th * L ≤ m.U A th L x β) (y : En Rg) : (m.net A th).val L x (.o β y) = 0 := by
  obtain ⟨-, p, p', ka, h1, h2, h3, h4, h5, h6⟩ := f.v_branch hL hx β _ _ _ rfl rfl fun i => rfl
  have t0 := mul_pos f.th0 hL
  have g0 : 0 ≤ A * m.g * L := by have := f.A2; have := f.g1; positivity
  rw [max_eq_left (by linarith)] at h1 h2
  rw [h1, sub_zero, max_eq_right t0.le] at h3
  have ct : m.chi A th * ka = 8 * A * m.g * L := by rw [h3, ← mul_assoc, f.chi_th]
  cases y with
  | l => rw [h4, ct, max_eq_left (by linarith [f.AL' hL hx β])]
  | r i => rw [h5, ct, max_eq_left (by linarith [(f.AL hL hx β i).1])]
  | e => rw [h6, h1, h2]; simp

/-- Lemma 5.2(c). -/
theorem out_c (β : Br) (hU : 2 * th * L < m.U A th L x β) (h0 : (m.net A th).val L x (.o β .l) ≠ 0) :
    1 / 2 * m.mu A * th * L ≤ (m.net A th).val L x (.o β .e) := by
  obtain ⟨-, p, p', ka, h1, h2, h3, h4, h5, h6⟩ := f.v_branch hL hx β _ _ _ rfl rfl fun i => rfl
  rw [max_eq_left (by linarith)] at h2
  have pos : 0 < A * (m.net A th).val L x (.hat (m.src β) .l) - m.chi A th * ka := by
    by_contra hcon
    exact h0 (h4.trans (max_eq_left (not_lt.1 hcon)))
  have := f.AL' hL hx β
  have ct : m.chi A th * (th * L / 2) = 4 * A * m.g * L := by
    have := f.chi_th; linear_combination L / 2 * this
  have k1 : ka < th * L / 2 := lt_of_mul_lt_mul_left (by linarith : m.chi A th * ka < m.chi A th * (th * L / 2)) f.chi0.le
  have k2 : th * L - p ≤ ka := by rw [h3]; exact le_max_right _ _
  rw [h6, h2]
  refine le_trans ?_ (le_max_right _ _)
  have := mul_le_mul_of_nonneg_left (by linarith : th * L / 2 ≤ p - 2 * 0) (by linarith [f.mu0] : 0 ≤ m.mu A)
  linarith

/-- Lemma 5.2(d). -/
theorem out_d (β β' : Br) (hs : m.src β = m.src β') (h1 : m.U A th L x β < 3 * th * L)
    (h2 : m.U A th L x β' < 3 * th * L) : β = β' := by
  by_contra hne
  obtain ⟨-, a2, -, a4, -⟩ := f.U_parts hL hx β _ _ _ rfl rfl fun i => rfl
  obtain ⟨-, b2, -, b4, -⟩ := f.U_parts hL hx β' _ _ _ rfl rfl fun i => rfl
  rw [← hs] at b2 b4
  have t1 := mul_le_mul_of_nonneg_right f.th1 hL.le
  have t0 := f.th0
  obtain ⟨i, h | h⟩ := f.sep β β' hne hs
  · have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (m.net A th).val L x (.hat (m.src β) .l))
    have q : 24 * th * (m.net A th).val L x (.hat (m.src β) .l) < 24 * th * (L / 4) := by
      linarith [(a4 i).2, (b4 i).1]
    have := lt_of_mul_lt_mul_left q (by positivity)
    linarith
  · have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (m.net A th).val L x (.hat (m.src β) .l))
    have q : 24 * th * (m.net A th).val L x (.hat (m.src β) .l) < 24 * th * (L / 4) := by
      linarith [(a4 i).1, (b4 i).2]
    have := lt_of_mul_lt_mul_left q (by positivity)
    linarith

/-- Lemma 5.2(e). -/
theorem out_e (β : Br) (y : En Rg) : 0 ≤ (m.net A th).val L x (.o β y) ∧
    (m.net A th).val L x (.o β y) ≤ m.cc A th y * L := by
  refine ⟨f.good.val_nonneg L x hx _, ?_⟩
  obtain ⟨-, p, p', ka, h1, h2, h3, h4, h5, h6⟩ := f.v_branch hL hx β _ _ _ rfl rfl fun i => rfl
  have t0 := mul_pos f.th0 hL
  have U0 := (f.U_parts hL hx β _ _ _ rfl rfl fun i => rfl).2.2.2.2
  have ka0 : 0 ≤ m.chi A th * ka := mul_nonneg f.chi0.le (by rw [h3]; exact le_max_left _ _)
  have c0 := mul_pos (f.cc0 y) hL
  cases y with
  | l => rw [h4]; exact max_le c0.le (by have := f.AL' hL hx β; simp only [AM.cc]; linarith)
  | r i => rw [h5]; exact max_le c0.le (by have := (f.AL hL hx β i).1; simp only [AM.cc]; linarith)
  | e =>
    rw [h6]; refine max_le c0.le ?_
    have : p - 2 * p' ≤ th * L := by
      rcases le_total (m.U A th L x β) (2 * th * L) with h | h
      · rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      · have : p ≤ th * L := by rw [h1]; exact max_le t0.le (by linarith)
        have : 0 ≤ p' := by rw [h2]; exact le_max_left _ _
        linarith
    have := mul_le_mul_of_nonneg_left this (by linarith [f.mu0] : 0 ≤ m.mu A)
    simp only [AM.cc]; linarith

/-- Equation (10): the new memory. -/
theorem F_mem (σ : St) (y : En Rg) : (m.net A th).F L x (.mem σ y) =
    min (m.cc A th y * L) (∑ β, if m.tgt β = σ then (m.net A th).val L x (.o β y) else 0) := by
  have g1 := f.vg L x (.ob σ y) (by simp [Gate.lev])
  simp only [AM.W, AM.bb] at g1
  have s0 : 0 ≤ ∑ β, if m.tgt β = σ then (m.net A th).val L x (.o β y) else 0 :=
    Finset.sum_nonneg fun β _ => by split_ifs; exacts [(f.out_e hL hx β y).1, le_rfl]
  have c0 := mul_pos (f.cc0 y) hL
  unfold Net.F
  rw [sum_w]
  change max 0 (m.cc A th y * L - (m.net A th).val L x (.ob σ y)) = _
  rw [g1]
  generalize (∑ β, if m.tgt β = σ then (m.net A th).val L x (.o β y) else 0) = s at s0 ⊢
  generalize m.cc A th y * L = q at c0 ⊢
  rcases le_total q s with h | h
  · rw [max_eq_left (by linarith : q - s ≤ 0), min_eq_left h, sub_zero, max_eq_right c0.le]
  · rw [max_eq_right (by linarith : 0 ≤ q - s), min_eq_right h, sub_sub_cancel, max_eq_right s0]

end Fits

/-- Proposition 5.3: without long `δ`-runs the network is mortal. -/
theorem Fits.mortal (f : Fits m A th) {n0 : ℕ} (hn : ¬ m.DRun (8 * th) n0) : Mortal (m.net A th) := by
  classical
  let v : ℝ → (Gate St Br Rg → ℝ) → Gate St Br Rg → ℝ := fun L x => (m.net A th).val L x
  -- facts about one step
  have F2 : ∀ L x, 0 < L → (∀ j, 0 ≤ x j) → ∀ β, x (.mem (m.src β) .l) = 0 → 3 * th * L ≤ m.U A th L x β :=
    fun L x hL hx β h0 => by
      have e := (f.v_bar_hat hL hx (m.src β) .l).1
      rw [h0, min_eq_left (by linarith)] at e
      have := (f.U_parts hL hx β _ _ _ rfl rfl fun i => rfl).2.1
      have := mul_le_mul_of_nonneg_right f.th1 hL.le
      linarith
  refine ⟨Fintype.card St * (n0 + 2), fun Ls xs Ad => ?_⟩
  let Act : ℕ → Br → Prop := fun k β => ∃ y, v (Ls k) (xs k) (.o β y) ≠ 0
  let al : ℕ → Finset St := fun k => Finset.univ.filter fun σ => ∃ y, xs k (.mem σ y) ≠ 0
  have hU : ∀ k β, Act k β → m.U A th (Ls k) (xs k) β < 3 * th * Ls k := fun k β ⟨y, hy⟩ => by
    by_contra hcon; exact hy (f.out_b (Ad.pos k) (Ad.nn k) β (not_lt.1 hcon) y)
  have a1 : ∀ k β, Act k β → m.src β ∈ al k := fun k β hβ => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, .l, fun h0 => ?_⟩
    exact absurd (F2 _ _ (Ad.pos k) (Ad.nn k) β h0) (not_le.2 (hU k β hβ))
  have next : ∀ k σ y, xs (k + 1) (.mem σ y) = min (m.cc A th y * Ls k)
      (∑ β, if m.tgt β = σ then v (Ls k) (xs k) (.o β y) else 0) := fun k σ y => by
    rw [Ad.next k _ rfl]; exact f.F_mem (Ad.pos k) (Ad.nn k) σ y
  have a2 : ∀ k σ, σ ∈ al (k + 1) → ∃ β, Act k β ∧ m.tgt β = σ := fun k σ hσ => by
    obtain ⟨-, y, hy⟩ := Finset.mem_filter.1 hσ
    by_contra hcon
    push Not at hcon
    refine hy ?_
    rw [next, Finset.sum_eq_zero fun β _ => ?_, min_eq_right (mul_pos (f.cc0 y) (Ad.pos k)).le]
    split_ifs with h
    · by_contra h'; exact hcon β ⟨y, h'⟩ h
    · rfl
  let B : ℕ → Finset Br := fun k => Finset.univ.filter (Act k)
  have b1 : ∀ k, (B k).card ≤ (al k).card := fun k =>
    Finset.card_le_card_of_injOn m.src (fun β hβ => a1 k β (Finset.mem_filter.1 hβ).2)
      fun β hβ β' hβ' e => f.out_d (Ad.pos k) (Ad.nn k) β β' e (hU k β (Finset.mem_filter.1 hβ).2)
        (hU k β' (Finset.mem_filter.1 hβ').2)
  have b2 : ∀ k, al (k + 1) ⊆ (B k).image m.tgt := fun k σ hσ => by
    obtain ⟨β, h1, h2⟩ := a2 k σ hσ
    exact Finset.mem_image.2 ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2⟩
  have b3 : ∀ k, (al (k + 1)).card ≤ (al k).card := fun k =>
    (Finset.card_le_card (b2 k)).trans (Finset.card_image_le.trans (b1 k))
  -- if no token disappears, each token is the output of one branch
  have link : ∀ k, (al (k + 1)).card = (al k).card → ∀ σ ∈ al (k + 1), ∃ β, Act k β ∧ m.tgt β = σ ∧
      ∀ y, xs (k + 1) (.mem σ y) = v (Ls k) (xs k) (.o β y) := fun k hk σ hσ => by
    obtain ⟨β, h1, h2⟩ := a2 k σ hσ
    refine ⟨β, h1, h2, fun y => ?_⟩
    have ci : ((B k).image m.tgt).card = (B k).card := by
      have := Finset.card_le_card (b2 k)
      have := Finset.card_image_le (s := B k) (f := m.tgt)
      have := b1 k
      omega
    have inj := Finset.card_image_iff.1 ci
    rw [next, Finset.sum_eq_single β (fun β' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h), if_pos h2,
      min_eq_right (f.out_e (Ad.pos k) (Ad.nn k) β y).2]
    split_ifs with h
    · by_contra h'
      exact hne (inj (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, y, h'⟩))
        (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)) (h.trans h2.symm))
    · rfl
  -- a chain of branches backwards in time
  have chain : ∀ (β0 : Br) k0 N, (∀ i ≤ N, (al (k0 + i)).card = (al k0).card) → ∀ σ ∈ al (k0 + N), ∃ β : ℕ → Br,
      (∀ i < N, Act (k0 + i) (β i) ∧ ∀ y, xs (k0 + i + 1) (.mem (m.tgt (β i)) y) =
        v (Ls (k0 + i)) (xs (k0 + i)) (.o (β i) y)) ∧
      (∀ i, i + 1 < N → m.src (β (i + 1)) = m.tgt (β i)) ∧ (∀ i, i + 1 = N → m.tgt (β i) = σ) := fun β0 k0 N => by
    induction N with
    | zero =>
      exact fun _ σ _ => ⟨fun _ => β0, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.succ_ne_zero _)⟩
    | succ N ih =>
      intro hc σ hσ
      obtain ⟨β', h1, h2, h3⟩ := link (k0 + N) ((hc (N + 1) le_rfl).trans (hc N (Nat.le_succ _)).symm) σ hσ
      obtain ⟨β, c1, c2, c3⟩ := ih (fun i hi => hc i (Nat.le_succ_of_le hi)) _ (a1 _ β' h1)
      refine ⟨fun i => if i < N then β i else β', fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · simp only [h, if_true]; exact c1 i h
        · simp only [lt_irrefl, if_false]; exact ⟨h1, fun y => by rw [h2]; exact h3 y⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · simp only [h, (Nat.lt_succ_self i).trans h, if_true]; exact c2 i h
        · have : ¬ i + 1 < N := by omega
          have h' : i < N := by omega
          simp only [this, h', if_true, if_false]; exact (c3 i h).symm
      · have : ¬ i < N := by omega
        simp only [this, if_false]; exact h2
  -- in `n0 + 2` steps some token disappears
  have drop : ∀ k, (al k).Nonempty → (al (k + (n0 + 2))).card < (al k).card := fun k0 hne => by
    have mono : ∀ i j, i ≤ j → (al (k0 + j)).card ≤ (al (k0 + i)).card := fun i j hij => by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact (b3 _).trans ih
    refine lt_of_le_of_ne (mono 0 _ (Nat.zero_le _)) fun hcard => hn ?_
    have hc : ∀ i ≤ n0 + 2, (al (k0 + i)).card = (al k0).card := fun i hi =>
      le_antisymm (mono 0 i (Nat.zero_le _)) (hcard.symm.le.trans (mono i _ hi))
    obtain ⟨σ, hσ⟩ : (al (k0 + (n0 + 2))).Nonempty := by
      rw [← Finset.card_pos, hcard]; exact Finset.card_pos.2 hne
    obtain ⟨β0, -⟩ := a2 (k0 + (n0 + 1)) σ hσ
    obtain ⟨β, c1, c2, -⟩ := chain β0 k0 (n0 + 2) hc σ hσ
    -- the hats of the token at step `i`
    let l : ℕ → ℝ := fun i => v (Ls (k0 + i)) (xs (k0 + i)) (.hat (m.src (β i)) .l)
    let r : ℕ → Rg → ℝ := fun i q => v (Ls (k0 + i)) (xs (k0 + i)) (.hat (m.src (β i)) (.r q))
    have good : ∀ i < n0 + 1, m.U A th (Ls (k0 + i)) (xs (k0 + i)) (β i) ≤ 2 * th * Ls (k0 + i) := fun i hi => by
      by_contra hcon
      have hcon := not_le.1 hcon
      have P := Ad.pos (k0 + i); have Q := Ad.pos (k0 + i + 1)
      have N := Ad.nn (k0 + i); have N' := Ad.nn (k0 + i + 1)
      obtain ⟨A2, -⟩ := c1 (i + 1) (by omega)
      have T := (c1 i (by omega)).2
      have src := c2 i (by omega)
      have U3 := hU _ _ A2
      rw [← add_assoc] at U3
      by_cases h0 : v (Ls (k0 + i)) (xs (k0 + i)) (.o (β i) .l) = 0
      · exact absurd (F2 _ _ Q N' (β (i + 1)) (by rw [src, T, h0])) (not_le.2 U3)
      · have e := f.out_c P N (β i) hcon h0
        have h1 := (f.U_parts Q N' (β (i + 1)) _ _ _ rfl rfl fun i => rfl).1
        rw [(f.v_bar_hat Q N' _ _).1, src, T] at h1
        have gr := mul_le_mul_of_nonneg_left (Ad.grow (k0 + i)) f.th0.le
        rw [f.G_eq] at gr
        have mu : 1 / 2 * m.mu A * th * Ls (k0 + i) = 3 * (th * (m.GG A * Ls (k0 + i))) := by unfold AM.mu; ring
        have t1 := mul_le_mul_of_nonneg_right f.th1 Q.le
        have : 3 * th * Ls (k0 + i + 1) ≤ min (v (Ls (k0 + i)) (xs (k0 + i)) (.o (β i) .e)) (4 * Ls (k0 + i + 1)) :=
          le_min (by linarith) (by linarith)
        linarith
    have parts := fun i => f.U_parts (Ad.pos (k0 + i)) (Ad.nn (k0 + i)) (β i) _ _ _ rfl rfl fun i => rfl
    have hp := fun i y => (f.v_bar_hat (Ad.pos (k0 + i)) (Ad.nn (k0 + i)) (m.src (β i)) y)
    have lpos : ∀ i < n0 + 1, 7 / 16 * Ls (k0 + i) ≤ l i := fun i hi => by
      have := (parts i).2.1; have := good i hi
      have := mul_le_mul_of_nonneg_right f.th1 (Ad.pos (k0 + i)).le
      simp only [l, v]; linarith
    refine ⟨β, fun i q => r i q / l i, fun i q => div_nonneg (hp i _).2.2.1 (hp i _).2.2.1, fun i hi q => ?_,
      fun i hi => ⟨c2 i (by omega), fun q => ?_⟩⟩
    · have P := Ad.pos (k0 + i)
      have lp := lpos i (by omega)
      have l0 : 0 < l i := by linarith
      have g1 := good i (by omega)
      have g2 := (parts i).2.2.2.1 q
      have t1 := mul_le_mul_of_nonneg_left lp f.th0.le
      have t2 := mul_pos f.th0 P
      rw [le_div_iff₀ l0, div_le_iff₀ l0]
      simp only [l, r, v] at *
      constructor <;> linarith [g2.1, g2.2]
    · have P := Ad.pos (k0 + i); have Q := Ad.pos (k0 + (i + 1))
      have l0 : 0 < l i := by have := lpos i (by omega); linarith
      have l1 : 0 < l (i + 1) := by have := lpos (i + 1) (by omega); linarith
      have T := (c1 i (by omega)).2
      have src := c2 i (by omega)
      obtain ⟨o1, o2, -⟩ := f.out_a P (Ad.nn (k0 + i)) (β i) (good i (by omega))
      have G1 := good (i + 1) (by omega)
      have t1 := mul_le_mul_of_nonneg_right f.th1 Q.le
      have A0 : 0 < A := by linarith [f.A2]
      -- the hats at step `i + 1` are not cut off
      have hl' : l (i + 1) = A * l i := by
        have a := (hp (i + 1) .l).1
        have b := (parts (i + 1)).2.2.1
        have : xs (k0 + (i + 1)) (.mem (m.src (β (i + 1))) .l) = A * l i := by rw [src]; exact (T .l).trans o1
        rw [this] at a
        change l (i + 1) = _ at a
        rcases min_cases (A * l i) (4 * Ls (k0 + (i + 1))) with ⟨e, -⟩ | ⟨e, -⟩
        · rw [a, e]
        · rw [e] at a; change l (i + 1) - _ ≤ _ at b; exfalso; linarith
      have hr' : r (i + 1) q = A * max 0 (m.a (β i) q * r i q + m.c (β i) q * l i) := by
        have a := (hp (i + 1) (.r q)).1
        have b := ((parts (i + 1)).2.2.2.1 q).2
        have b' := (parts (i + 1)).2.2.1
        have : xs (k0 + (i + 1)) (.mem (m.src (β (i + 1))) (.r q)) =
            A * max 0 (m.a (β i) q * r i q + m.c (β i) q * l i) := by rw [src]; exact (T (.r q)).trans (o2 q)
        rw [this] at a
        change r (i + 1) q = _ at a
        rcases min_cases (A * max 0 (m.a (β i) q * r i q + m.c (β i) q * l i)) (4 * Ls (k0 + (i + 1))) with
          ⟨e, -⟩ | ⟨e, -⟩
        · rw [a, e]
        · rw [e] at a
          change r (i + 1) q - _ * l (i + 1) ≤ _ at b; change l (i + 1) - _ ≤ _ at b'
          have := mul_le_mul_of_nonneg_right (f.hi1 (β (i + 1)) q) l1.le
          exfalso; linarith
      beta_reduce
      rw [hl', hr', mul_div_mul_left _ _ A0.ne']
      have : m.a (β i) q * (r i q / l i) + m.c (β i) q = (m.a (β i) q * r i q + m.c (β i) q * l i) / l i := by
        field_simp
      rw [this, max_div_div_right l0.le 0 _ |>.symm.trans (by rw [zero_div])]
  have fin : ∀ j, (al (j * (n0 + 2))).card + j ≤ Fintype.card St ∨ al (j * (n0 + 2)) = ∅ := fun j => by
    induction j with
    | zero => left; exact Finset.card_le_univ _
    | succ j ih =>
      rcases Finset.eq_empty_or_nonempty (al (j * (n0 + 2))) with h | h
      · right
        have : ∀ i, al (j * (n0 + 2) + i) = ∅ := fun i => by
          induction i with
          | zero => exact h
          | succ i ih' => exact Finset.card_eq_zero.1 (Nat.le_zero.1 ((b3 _).trans (by
            change (al (j * (n0 + 2) + i)).card ≤ 0; rw [ih']; exact le_rfl)))
        rw [Nat.succ_mul]; exact this _
      · left
        have := drop _ h
        rw [Nat.succ_mul]
        rcases ih with ih | ih
        · omega
        · rw [ih] at h; exact absurd h Finset.not_nonempty_empty
  have done : al (Fintype.card St * (n0 + 2)) = ∅ := by
    rcases fin (Fintype.card St) with h | h
    · exact Finset.card_eq_zero.1 (by omega)
    · exact h
  intro j hj
  cases j with
  | mem σ y =>
    by_contra h
    have : σ ∈ al (Fintype.card St * (n0 + 2)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, y, h⟩
    rw [done] at this; exact absurd this (Finset.notMem_empty _)
  | _ => simp [AM.net, Gate.lev] at hj

end Orthant
