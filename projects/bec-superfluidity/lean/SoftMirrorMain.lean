import SoftMirror
import SoftPerm

/-! Correlations do not increase across a reflection plane, with soft and hard-core sites. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone Reflect

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {v : X → ℝ} {R : Mirror w v}

/-! ### Folded ladder operators -/

def Vl (R : Mirror w v) (hard : X → Bool) (x : X) : Op2 X := open Classical in
  if R.A x then F0 hard x else if R.A (R.θ x) then F1 hard (R.θ x) else ten (low hard x) 1
def Vd (R : Mirror w v) (hard : X → Bool) (x : X) : Op2 X := open Classical in
  if R.A x then F0d hard x else if R.A (R.θ x) then F1d hard (R.θ x) else ten (rai hard x) 1

theorem Bl_sh (x : X) : Sh hard (Bl R hard x) 1 0 := by
  unfold Bl; split_ifs; exacts [(low_sh2 _).2, (low_sh2 _).1]

theorem Vl_sh (x : X) : Sh hard (Vl R hard x) 1 0 := by
  unfold Vl; split_ifs; exacts [F0_sh x, F1_sh _, (low_sh2 x).1]

theorem Bd_adj (x : X) : Adj (Bd R hard x) (Bl R hard x) := by
  unfold Bd Bl; split_ifs
  exacts [adj_ten star_one (star_rai _), adj_ten (star_rai _) star_one]

theorem Vd_adj (x : X) : Adj (Vd R hard x) (Vl R hard x) := by
  unfold Vd Vl; split_ifs
  exacts [F0_adj x, F1_adj _, adj_ten (star_rai _) star_one]

theorem fold_low (x : X) (N : ℕ) : mat hard N (N + 1) (Bl R hard x) * VS hard (half R) (N + 1) =
    VS hard (half R) N * mat hard N (N + 1) (Vl R hard x) := by
  unfold Bl Vl
  by_cases hx : R.A x
  · rw [if_neg (R.disjoint x hx), if_pos hx]
    exact (VS_low ((mem_half R).mpr hx) N).1
  · rw [if_neg hx]
    split_ifs with hx'
    · exact (VS_low ((mem_half R).mpr hx') N).2
    · refine VS_other (low_sh2 x).1 (fun y hy => ?_) (fun p q hne y hy => ?_) (by omega)
      · have hxy : x ≠ y := fun e => hx (e ▸ (mem_half R).mp hy)
        exact (ten_commute (comm_low_low x y) (Commute.one_left _)).sub_right
          (ten_commute (comm_low_rai hxy) (Commute.one_left _))
      · have hxy : y ≠ x := fun e => hx (e ▸ (mem_half R).mp hy)
        rw [ent_ten] at hne
        refine ⟨?_, by rw [one_local (right_ne_zero_of_mul hne)]⟩
        rw [(low_support (left_ne_zero_of_mul hne)).1, Function.update_of_ne hxy]

theorem fold_hop (x y : X) (N : ℕ) : mat hard N N (Bd R hard x * Bl R hard y) * VS hard (half R) N =
    VS hard (half R) N * mat hard N N (Vd R hard x * Vl R hard y) :=
  VS_bil (Bl_sh y) (Vl_sh y) (fold_low y)
    (fun M => VS_adj (Bd_adj x) (Vd_adj x) (fold_low x M)) N

theorem Wm_hop (hi : Inv R hard) (x y : X) (N : ℕ) :
    mat hard N N (Vd R hard x * Vl R hard y) * Wm R hard N = Wm R hard N * block (hop x y) N := by
  refine Wm_mul ?_ (fold_hop x y N)
  rw [hop_word]
  exact Jm_mul hi ((img_rai hi x).mul (img_low hi y)) N

/-! ### Signs of the folded hops -/

omit [Fintype X] in
theorem F_add (x : X) : F0 hard x + F1 hard x = (2 * rt) • C hard x ∧
    F0d hard x + F1d hard x = (2 * rt) • Cd hard x := by
  constructor
  · unfold F0 F1; module
  · unfold F0d F1d; module

omit [Fintype X] in
theorem F_sub (x : X) : F0 hard x - F1 hard x = (2 * rt * Complex.I) • S hard x ∧
    F0d hard x - F1d hard x = (-(2 * rt * Complex.I)) • Sd hard x := by
  constructor
  · unfold F0 F1; module
  · unfold F0d F1d; module

theorem rt2_nonneg : (0 : ℂ) ≤ 2 * rt := by
  have : (0 : ℝ) ≤ 2 * (Real.sqrt 2 / 2) := by positivity
  unfold rt
  exact_mod_cast Complex.zero_le_real.mpr this

omit [Fintype X] [DecidableEq X] in
theorem Pos.smul' {T : Op2 X} (h : Pos T) {c : ℂ} (hc : 0 ≤ c) : Pos (c • T) := fun p q => by
  rw [ent_smul]; exact mul_nonneg hc (h p q)

theorem sum_pos_C (x y : X) (N : ℕ) :
    Metzler (mat hard N N (F0d hard x * F0 hard y + F1d hard x * F1 hard y)) := by
  rw [(F_products x y).1]
  exact (mat_nn (((Cd_pos x).mul (C_pos y)).add ((Sd_pos x).mul (S_pos y))) N).metzler

theorem Dt_metzler (x : X) (N : ℕ) : Metzler (Dt hard x N) := by
  have := Metzler.diagonal (n := Sector₂ hard N) fun p => ((p.1.1.1 x : ℝ) - (p.1.2.1 x : ℝ))
  refine (congrArg Metzler ?_).mp this
  rw [Dt]
  congr 1
  funext p
  push_cast
  rfl

theorem cross_metzler (x : X) (N : ℕ) :
    Metzler (mat hard N N (F0d hard x * F1 hard x + F1d hard x * F0 hard x)) := by
  rw [(F_products x x).2.1, mat_CC_sub]
  exact Dt_metzler x N

/-- A hop and its mirror image have nonnegative off-diagonal entries together. -/
theorem pair_metzler {x y : X} (hw : w x y ≠ 0) (N : ℕ) :
    Metzler (mat hard N N (Vd R hard x * Vl R hard y) +
      mat hard N N (Vd R hard (R.θ x) * Vl R hard (R.θ y))) := by
  have hw' : w (R.θ x) (R.θ y) ≠ 0 := by rwa [R.weight]
  have l₁ {x : X} (h : R.A x) : Vl R hard x = F0 hard x := if_pos h
  have l₂ {x : X} (h : R.A x) : Vl R hard (R.θ x) = F1 hard x := by
    rw [Vl, if_neg (R.disjoint x h), R.invol, if_pos h]
  have d₁ {x : X} (h : R.A x) : Vd R hard x = F0d hard x := if_pos h
  have d₂ {x : X} (h : R.A x) : Vd R hard (R.θ x) = F1d hard x := by
    rw [Vd, if_neg (R.disjoint x h), R.invol, if_pos h]
  have nf {x : X} (h : R.θ x = x) : ¬R.A x := fun hA => R.disjoint x hA (by rwa [h])
  have l₃ {x : X} (h : R.θ x = x) : Vl R hard x = ten (low hard x) 1 := by
    rw [Vl, if_neg (nf h), if_neg (by rw [h]; exact nf h)]
  have d₃ {x : X} (h : R.θ x = x) : Vd R hard x = ten (rai hard x) 1 := by
    rw [Vd, if_neg (nf h), if_neg (by rw [h]; exact nf h)]
  have pl (x : X) : Pos (ten (low hard x) 1) := (Pos.low x).ten Pos.one
  have pr (x : X) : Pos (ten (rai hard x) 1) := (Pos.rai x).ten Pos.one
  rw [← mat_add]
  rcases R.cover x with hx | hx | hx <;> rcases R.cover y with hy | hy | hy
  · rw [l₁ hy, l₂ hy, d₁ hx, d₂ hx]
    exact sum_pos_C x y N
  · obtain rfl := R.bridge x y hx hy hw
    rw [R.invol, d₁ hx, d₂ hx, l₁ hx, l₂ hx]
    exact cross_metzler x N
  · rw [hy, l₃ hy, d₁ hx, d₂ hx, ← add_mul, (F_add x).2, smul_mul_assoc]
    exact (mat_nn (((Cd_pos x).mul (pl y)).smul' rt2_nonneg) N).metzler
  · have h := R.bridge (R.θ x) (R.θ y) hx (by rwa [R.invol]) hw'
    rw [R.invol] at h
    subst h
    rw [R.invol] at *
    rw [d₂ hy, l₁ hy, d₁ hy, l₂ hy, add_comm]
    exact cross_metzler y N
  · have e₂ := d₂ hx
    have e₄ := l₂ hy
    rw [R.invol] at e₂ e₄
    rw [d₁ hx, e₂, l₁ hy, e₄, add_comm]
    exact sum_pos_C _ _ N
  · have e₂ := d₂ hx
    rw [R.invol] at e₂
    rw [hy, l₃ hy, d₁ hx, e₂, ← add_mul, add_comm, (F_add _).2, smul_mul_assoc]
    exact (mat_nn (((Cd_pos _).mul (pl y)).smul' rt2_nonneg) N).metzler
  · rw [hx, d₃ hx, l₁ hy, l₂ hy, ← mul_add, (F_add y).1, mul_smul_comm]
    exact (mat_nn (((pr x).mul (C_pos y)).smul' rt2_nonneg) N).metzler
  · have e₂ := l₂ hy
    rw [R.invol] at e₂
    rw [hx, d₃ hx, l₁ hy, e₂, ← mul_add, add_comm, (F_add _).1, mul_smul_comm]
    exact (mat_nn (((pr x).mul (C_pos _)).smul' rt2_nonneg) N).metzler
  · rw [hx, hy, d₃ hx, l₃ hy]
    exact (mat_nn (((pr x).mul (pl y)).add ((pr x).mul (pl y))) N).metzler

/-! ### The on-site energies -/

open Classical in
/-- Parameters on the half and on the fixed sites. -/
def onHalf (R : Mirror w v) (f : X → ℝ) (x : X) : ℝ := if R.A x then f x else 0
open Classical in
def onFix (R : Mirror w v) (f : X → ℝ) (x : X) : ℝ := if R.θ x = x then f x else 0

/-- The energy without its constraint. -/
def en1 (U v : X → ℝ) (q : Occ X) : ℝ :=
  ∑ x, (U x / 2 * ((q x : ℝ) * ((q x : ℝ) - 1)) + v x * (q x : ℝ))

variable {U : X → ℝ}

theorem en_split (hU : ∀ x, U (R.θ x) = U x) (q : Occ X) :
    en1 (onHalf R U) (onHalf R v) (emb R q).1 + en1 (onHalf R U) (onHalf R v) (emb R q).2 +
      en1 (onFix R U) (onFix R v) (emb R q).1 = en1 U v q := by
  classical
  let e : X → ℝ := fun x => U x / 2 * ((q x : ℝ) * ((q x : ℝ) - 1)) + v x * (q x : ℝ)
  have h₂ : en1 (onHalf R U) (onHalf R v) (emb R q).2 = ∑ x, if R.A (R.θ x) then e x else 0 := by
    refine Eq.trans ?_ (Equiv.sum_comp (permR R) _)
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = if R.A (R.θ (R.θ x)) then e (R.θ x) else 0
    rw [R.invol]
    by_cases hx : R.A x
    · simp [onHalf, emb, hx, e, hU, R.energy]
    · simp [onHalf, hx]
  rw [h₂, en1, en1, en1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases R.cover x with hx | hx | hx
  · have h₁ := R.disjoint x hx
    have h₃ : R.θ x ≠ x := fun h => h₁ (by rwa [h])
    simp [onHalf, onFix, emb, hx, h₁, h₃]
  · have h₁ : ¬R.A x := fun h => R.disjoint x h hx
    have h₃ : R.θ x ≠ x := fun h => h₁ (by rwa [h] at hx)
    simp [onHalf, onFix, hx, h₁, h₃, e]
  · have h₁ : ¬R.A x := fun h => R.disjoint x h (by rwa [hx])
    simp [onHalf, onFix, emb, hx, h₁]

theorem Tt_fold {x : X} (hx : R.A x) (N : ℕ) :
    Tt hard x N * VS hard (half R) N = VS hard (half R) N * Tt hard x N ∧
    Dt hard x N * VS hard (half R) N = VS hard (half R) N *
      (Complex.I • mat hard N N (Cd hard x * S hard x - Sd hard x * C hard x)) := by
  have h₀ := fold_hop (R := R) (hard := hard) x x N
  have h₁ := fold_hop (R := R) (hard := hard) (R.θ x) (R.θ x) N
  have b₀ : Bd R hard x * Bl R hard x = ten (nu hard x) 1 := by
    rw [Bd, Bl, if_neg (R.disjoint x hx), if_neg (R.disjoint x hx), ten_mul, one_mul]; rfl
  have b₁ : Bd R hard (R.θ x) * Bl R hard (R.θ x) = ten 1 (nu hard x) := by
    rw [Bd, Bl, R.invol, if_pos hx, if_pos hx, ten_mul, one_mul]; rfl
  have v₀ : Vd R hard x * Vl R hard x = F0d hard x * F0 hard x := by
    rw [Vd, Vl, if_pos hx, if_pos hx]
  have v₁ : Vd R hard (R.θ x) * Vl R hard (R.θ x) = F1d hard x * F1 hard x := by
    rw [Vd, Vl, if_neg (R.disjoint x hx), if_neg (R.disjoint x hx), R.invol, if_pos hx, if_pos hx]
  rw [b₀, v₀] at h₀
  rw [b₁, v₁] at h₁
  constructor
  · rw [← mat_K2_self]
    change mat hard N N (ten (nu hard x) 1 + ten 1 (nu hard x)) * _ = _
    rw [mat_add, Matrix.add_mul, h₀, h₁, ← Matrix.mul_add, ← mat_add, (F_products x x).1, mat_CC_add,
      ← mat_K2_self]
  · rw [← mat_Del, Del, mat_sub, Matrix.sub_mul, h₀, h₁, ← Matrix.mul_sub, ← mat_sub,
      (F_products x x).2.2]
    rfl

theorem rest_fold (β : ℝ) (N : ℕ) :
    ((-β : ℂ) • diagonal fun p : Sector₂ hard N => (en2 (onHalf R U) (onHalf R v) p : ℂ)) *
      VS hard (half R) N = VS hard (half R) N * rest (onHalf R U) (onHalf R v) β hard N := by
  classical
  have hI := Complex.I_mul_I
  rw [energy_diag, rest, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : R.A x
  · obtain ⟨t₁, t₂⟩ := Tt_fold (hard := hard) hx N
    obtain ⟨h₁, h₂⟩ := CS_sh (hard := hard) x
    have e : Complex.I • mat hard N N (Cd hard x * S hard x - Sd hard x * C hard x) *
        Complex.I • mat hard N N (Cd hard x * S hard x - Sd hard x * C hard x) =
        -(mat hard N N (Cd hard x * S hard x * (Cd hard x * S hard x)) +
        mat hard N N (Sd hard x * C hard x * (Sd hard x * C hard x)) -
        mat hard N N (Cd hard x * S hard x * (Sd hard x * C hard x) +
          Sd hard x * C hard x * (Cd hard x * S hard x))) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, neg_one_smul, mat_sub, mat_add,
        ← mat_mul _ h₁ (M := N) (by omega), ← mat_mul _ h₂ (M := N) (by omega),
        ← mat_mul _ h₂ (M := N) (by omega), ← mat_mul _ h₁ (M := N) (by omega)]
      noncomm_ring
    have tt₂ : Tt hard x N * Tt hard x N * VS hard (half R) N =
        VS hard (half R) N * (Tt hard x N * Tt hard x N) := by
      rw [Matrix.mul_assoc, t₁, ← Matrix.mul_assoc, t₁, Matrix.mul_assoc]
    have dd₂ : Dt hard x N * Dt hard x N * VS hard (half R) N = VS hard (half R) N *
        -(mat hard N N (Cd hard x * S hard x * (Cd hard x * S hard x)) +
        mat hard N N (Sd hard x * C hard x * (Sd hard x * C hard x)) -
        mat hard N N (Cd hard x * S hard x * (Sd hard x * C hard x) +
          Sd hard x * C hard x * (Cd hard x * S hard x))) := by
      rw [← e, Matrix.mul_assoc, t₂, ← Matrix.mul_assoc, t₂, Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, tt₂, dd₂, t₁]
    simp only [← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.mul_sub]
    congr 1
    push_cast
    module
  · simp [rep, onHalf, hx]

/-! ### The folded generator -/

theorem T0_block (β : ℝ) (N : ℕ) : block (hard := hard) (T0 w U v β) N =
    (∑ x, ∑ y, ((β * w x y : ℝ) : ℂ) • block (hop x y) N) +
      diagonal fun p => ((-β * en1 U v p.1.1 : ℝ) : ℂ) := by
  ext p q
  rw [block, T0, ham_zero, Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply, mul_add,
    neg_mul_neg, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_apply, block, smul_eq_mul]
    push_cast
    ring
  · by_cases hpq : p = q
    · subst hpq
      simp only [if_true]
      rw [show energy U v p.1 = en1 U v p.1.1 from rfl]
      push_cast
      ring
    · have : p.1 ≠ q.1 := fun e => hpq (Subtype.ext e)
      simp [hpq, this]

theorem hop_pairs (β : ℝ) (N : ℕ) : ∑ x, ∑ y, ((β * w x y : ℝ) : ℂ) • block (hard := hard) (hop x y) N =
    ∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) •
      (block (hop x y) N + block (hop (R.θ x) (R.θ y)) N) := by
  have h₁ : ∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) • block (hard := hard) (hop (R.θ x) (R.θ y)) N =
      ∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) • block (hop x y) N := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp (permR R) _)
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (Equiv.sum_comp (permR R) _)
    change _ = ((β * w (R.θ x) (R.θ y) / 2 : ℝ) : ℂ) • block (hop (R.θ x) (R.θ y)) N
    rw [R.weight]
  simp only [smul_add, Finset.sum_add_distrib, h₁]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_smul]
  congr 1
  push_cast
  ring

variable (R U) in
def Gf (β : ℝ) (hard : X → Bool) (N : ℕ) : Matrix (Sector₂ hard N) (Sector₂ hard N) ℂ :=
  (∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) • (mat hard N N (Vd R hard x * Vl R hard y) +
      mat hard N N (Vd R hard (R.θ x) * Vl R hard (R.θ y)))) +
    (rest (onHalf R U) (onHalf R v) β hard N +
      diagonal fun p => ((-β * en1 (onFix R U) (onFix R v) p.1.1.1 : ℝ) : ℂ))

theorem Gf_metzler {β : ℝ} (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ) :
    Metzler (Gf R U β hard N) := by
  refine Metzler.add (Metzler.sum _ fun x _ => Metzler.sum _ fun y _ => ?_)
    ((rest_metzler _ _ β hb (fun x => ?_) N).add (Metzler.diagonal _))
  · by_cases h : w x y = 0
    · rw [h, mul_zero, zero_div, Complex.ofReal_zero, zero_smul]
      exact Metzler.zero
    · exact (pair_metzler h N).smul (div_nonneg (mul_nonneg hb (hw x y)) (by norm_num))
  · unfold onHalf
    split_ifs
    exacts [hU x, le_rfl]

theorem Gf_mul (hi : Inv R hard) (hU : ∀ x, U (R.θ x) = U x) (β : ℝ) (N : ℕ) :
    Gf R U β hard N * Wm R hard N = Wm R hard N * block (T0 w U v β) N := by
  classical
  have hd : (rest (onHalf R U) (onHalf R v) β hard N +
      diagonal fun p => ((-β * en1 (onFix R U) (onFix R v) p.1.1.1 : ℝ) : ℂ)) * Wm R hard N =
      Wm R hard N * diagonal fun p => ((-β * en1 U v p.1.1 : ℝ) : ℂ) := by
    refine Wm_mul (T₂ := ((-β : ℂ) • diagonal fun p : Sector₂ hard N =>
      (en2 (onHalf R U) (onHalf R v) p : ℂ)) +
      diagonal fun p => ((-β * en1 (onFix R U) (onFix R v) p.1.1.1 : ℝ) : ℂ)) ?_ ?_
    · rw [← diagonal_smul, diagonal_add]
      refine Jm_diagonal hi (d₂ := fun r => (-β : ℂ) * ((en1 (onHalf R U) (onHalf R v) r.1 +
        en1 (onHalf R U) (onHalf R v) r.2 : ℝ) : ℂ) +
        ((-β * en1 (onFix R U) (onFix R v) r.1 : ℝ) : ℂ))
        (d := fun q => ((-β * en1 U v q : ℝ) : ℂ)) fun q => ?_
      rw [← en_split (R := R) hU q]
      push_cast
      ring
    · rw [Matrix.add_mul, Matrix.mul_add, rest_fold]
      congr 1
      refine VS_diagonal (d := fun r => ((-β * en1 (onFix R U) (onFix R v) r.1 : ℝ) : ℂ))
        (fun p q h => ?_) N
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : R.θ x = x
      · have : x ∉ half R := fun hm => by
          have := (mem_half R).mp hm
          exact R.disjoint x this (by rwa [hx])
        rw [(h x this).1]
      · simp [onFix, hx]
  rw [T0_block, hop_pairs (R := R), Gf, Matrix.add_mul, Matrix.mul_add, hd]
  congr 1
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Wm_hop hi, Wm_hop hi]

/-! ### The comparison -/

variable {β : ℝ}

/-- In each sector, moving one endpoint to its mirror image does not increase the trace. -/
theorem trace_mirror_le (h : Sys w U β) (hi : Inv R hard) (hU : ∀ x, U (R.θ x) = U x) {x y : X}
    (hx : R.A x) (hy : R.A y) (N : ℕ) :
    trace (eK w U v β hard N * block (hop x (R.θ y)) N) ≤
      trace (eK w U v β hard N * block (hop x y) N) := by
  obtain ⟨T', hT'⟩ : ∃ T', T' = mat hard N N
      ((Vd R hard x - Vd R hard (R.θ x)) * (Vl R hard y - Vl R hard (R.θ y))) := ⟨_, rfl⟩
  have l₁ : Vl R hard y = F0 hard y := if_pos hy
  have l₂ : Vl R hard (R.θ y) = F1 hard y := by
    rw [Vl, if_neg (R.disjoint y hy), R.invol, if_pos hy]
  have d₁ : Vd R hard x = F0d hard x := if_pos hx
  have d₂ : Vd R hard (R.θ x) = F1d hard x := by
    rw [Vd, if_neg (R.disjoint x hx), R.invol, if_pos hx]
  have hn : Nn T' := by
    rw [hT', l₁, l₂, d₁, d₂, (F_sub x).2, (F_sub y).1, smul_mul_assoc, mul_smul_comm, smul_smul]
    refine mat_nn (((Sd_pos x).mul (S_pos y)).smul' ?_) N
    have e : -(2 * rt * Complex.I) * (2 * rt * Complex.I) = 2 := by
      linear_combination (-4 * Complex.I * Complex.I) * rt_sq - 2 * Complex.I_mul_I
    rw [e]
    norm_num
  have hT : T' * Wm R hard N = Wm R hard N * (block (hop x y) N - block (hop x (R.θ y)) N -
      block (hop (R.θ x) y) N + block (hop (R.θ x) (R.θ y)) N) := by
    rw [hT', sub_mul, mul_sub, mul_sub, mat_sub, mat_sub, mat_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.sub_mul, Wm_hop hi, Wm_hop hi, Wm_hop hi, Wm_hop hi]
    simp only [Matrix.mul_add, Matrix.mul_sub]
    abel
  have key := mirror_trace_nonneg hi (Gf_mul hi hU β N) hT
    (Gf_metzler h.hb.le h.hw (fun x => (h.hU x).le) N) hn
  have hp (x y : X) := trace_hop_perm (β := β) (hard := hard) (permR R) R.weight hU R.energy hi x y N
  have p₁ : trace (eK w U v β hard N * block (hop (R.θ x) (R.θ y)) N) = _ := hp x y
  have p₂ : trace (eK w U v β hard N * block (hop (R.θ x) y) N) =
      trace (eK w U v β hard N * block (hop x (R.θ y)) N) := by
    have : trace (eK w U v β hard N * block (hop (R.θ x) (R.θ (R.θ y))) N) = _ := hp x (R.θ y)
    rwa [R.invol] at this
  change 0 ≤ trace (eK w U v β hard N * _) at key
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, trace_add, trace_sub, trace_sub, p₁, p₂] at key
  have e : trace (eK w U v β hard N * block (hop x y) N) -
      trace (eK w U v β hard N * block (hop x (R.θ y)) N) -
      trace (eK w U v β hard N * block (hop x (R.θ y)) N) +
      trace (eK w U v β hard N * block (hop x y) N) =
      ((2 : ℝ) : ℂ) * (trace (eK w U v β hard N * block (hop x y) N) -
      trace (eK w U v β hard N * block (hop x (R.θ y)) N)) := by push_cast; ring
  rw [e, Complex.le_def, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at key
  rw [← sub_nonneg, Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im] at key ⊢
  exact ⟨by linarith [key.1], by linarith [key.2]⟩

theorem corr_mirror_le (h : Sys w U β) (hi : Inv R hard) (hU : ∀ x, U (R.θ x) = U x) {x y : X}
    (hx : R.A x) (hy : R.A y) : corr hard w U v β x (R.θ y) ≤ corr hard w U v β x y := by
  unfold corr
  refine div_le_div_of_nonneg_right ?_ (Zp_pos h).le
  exact Summable.tsum_le_tsum (fun N => (Complex.le_def.mp (trace_mirror_le h hi hU hx hy N)).1)
    (tt_real h (mild_hop _ _) (hop_nonneg _ _)).2.2 (tt_real h (mild_hop _ _) (hop_nonneg _ _)).2.2

end Bec.Soft

#print axioms Bec.Soft.corr_mirror_le
