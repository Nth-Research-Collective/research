import SoftPerm2
import SoftMain

/-! Bounds for the midpoint cost in one sector of two copies. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ} {M : ℕ}

abbrev Mat₂ (hard : X → Bool) (M : ℕ) : Type := Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ

/-! ### Weighted exchange and number operators -/

variable (hard) in
def Bm (c : X → ℝ) (M : ℕ) : Mat₂ hard M := ∑ u, (c u : ℂ) • mat hard M M (E2 hard u u)
variable (hard) in
def Ym (c : X → ℝ) (M : ℕ) : Mat₂ hard M := ∑ u, (c u : ℂ) • mat hard M M (K2 hard u u)

def bv (c : X → ℝ) (p : Occ2 X) : ℝ := ∑ u, c u * ((p.1 u : ℝ) - (p.2 u : ℝ))
def yv (c : X → ℝ) (p : Occ2 X) : ℝ := ∑ u, c u * ((p.1 u : ℝ) + (p.2 u : ℝ))

theorem sum_diagonal {n : Type} [Fintype n] [DecidableEq n] (c : X → ℝ) (f : X → n → ℝ) :
    ∑ u, (c u : ℂ) • diagonal (fun p => ((f u p : ℝ) : ℂ)) =
      diagonal fun p => ((∑ u, c u * f u p : ℝ) : ℂ) := by
  ext p q
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs
  · push_cast; rfl
  · simp

theorem Dt_real (u : X) : Dt hard u M = diagonal fun p =>
    (((((occ p).1 u : ℕ) : ℝ) - (((occ p).2 u : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [Dt]; congr 1; funext p; push_cast; rfl
theorem Tt_real (u : X) : Tt hard u M = diagonal fun p =>
    (((((occ p).1 u : ℕ) : ℝ) + (((occ p).2 u : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [Tt]; congr 1; funext p; push_cast; rfl

theorem cj_Bm (c : X → ℝ) : cj hard M (Bm hard c M) = diagonal fun p => (bv c (occ p) : ℂ) := by
  rw [Bm, map_sum]
  simp only [map_smul, cj_exchange, Dt_real]
  exact sum_diagonal c fun u p => (((occ p).1 u : ℕ) : ℝ) - (((occ p).2 u : ℕ) : ℝ)

theorem Ym_eq (c : X → ℝ) : Ym hard c M = diagonal fun p => (yv c (occ p) : ℂ) := by
  rw [Ym]
  simp only [mat_K2_self, Tt_real]
  exact sum_diagonal c fun u p => (((occ p).1 u : ℕ) : ℝ) + (((occ p).2 u : ℕ) : ℝ)

theorem cj_Ym (c : X → ℝ) : cj hard M (Ym hard c M) = Ym hard c M := by
  rw [Ym, map_sum]
  simp only [map_smul, mat_K2_self, cj_Tt]

theorem yv_one (p : Sector₂ hard M) : yv (fun _ => 1) (occ p) = M := by
  have h : num2 (occ p) = M := p.2
  simp only [yv, one_mul]
  rw [Finset.sum_add_distrib]
  exact_mod_cast h

omit [DecidableEq X] in
theorem abs_bv_le {c : X → ℝ} (hc : ∀ u, 0 ≤ c u) (p : Occ2 X) : |bv c p| ≤ yv c p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_nonneg (hc u)]
  refine mul_le_mul_of_nonneg_left ?_ (hc u)
  have h₁ : (0 : ℝ) ≤ p.1 u := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ p.2 u := Nat.cast_nonneg _
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq X] in
theorem yv_nonneg {c : X → ℝ} (hc : ∀ u, 0 ≤ c u) (p : Occ2 X) : 0 ≤ yv c p :=
  (abs_nonneg _).trans (abs_bv_le hc p)

/-! ### Midpoint products -/

theorem antiComm_diagonal {n : Type} [Fintype n] [DecidableEq n] (f : n → ℂ) (T : Matrix n n ℂ)
    (p q : n) : antiComm (diagonal f) T p q = (f p + f q) * T p q := by
  rw [antiComm, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

variable (hard) in
/-- The double midpoint of a bond matrix. -/
def qf (c d : X → ℝ) (T : Mat₂ hard M) : Mat₂ hard M :=
  (1 / 4 : ℂ) • antiComm (Bm hard c M) (antiComm (Bm hard d M) T)

theorem map_antiComm (S T : Mat₂ hard M) :
    cj hard M (antiComm S T) = antiComm (cj hard M S) (cj hard M T) := by
  rw [antiComm, map_add, map_mul, map_mul, antiComm]

theorem cj_qf (c d : X → ℝ) (T : Mat₂ hard M) (p q : Sector₂ hard M) :
    cj hard M (qf hard c d T) p q = (((bv c (occ p) + bv c (occ q)) / 2 *
      ((bv d (occ p) + bv d (occ q)) / 2) : ℝ) : ℂ) * cj hard M T p q := by
  rw [qf, map_smul, map_antiComm, map_antiComm, cj_Bm, cj_Bm, Matrix.smul_apply, antiComm_diagonal,
    antiComm_diagonal, smul_eq_mul]
  push_cast
  ring

theorem Nn.anti {n : Type} [Fintype n] {S T : Matrix n n ℂ} (hS : Nn S) (hT : Nn T) :
    Nn (antiComm S T) := (hS.mul hT).add (hT.mul hS)

theorem E2_pos (x y : X) : Pos (E2 hard x y) :=
  ((Pos.rai x).ten (Pos.low y)).add ((Pos.low y).ten (Pos.rai x))
theorem K2_pos (x y : X) : Pos (K2 hard x y) :=
  (((Pos.rai x).mul (Pos.low y)).ten Pos.one).add (Pos.one.ten ((Pos.rai x).mul (Pos.low y)))

theorem Nn.sum {n ι : Type} [Fintype n] (s : Finset ι) {T : ι → Matrix n n ℂ}
    (h : ∀ i ∈ s, Nn (T i)) : Nn (∑ i ∈ s, T i) := fun p q => by
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi p q

theorem Bm_nn {c : X → ℝ} (hc : ∀ u, 0 ≤ c u) : Nn (Bm hard c M) :=
  Nn.sum _ fun u _ => (mat_nn (E2_pos u u) M).smul (Complex.zero_le_real.mpr (hc u))
theorem Ym_nn {c : X → ℝ} (hc : ∀ u, 0 ≤ c u) : Nn (Ym hard c M) :=
  Nn.sum _ fun u _ => (mat_nn (K2_pos u u) M).smul (Complex.zero_le_real.mpr (hc u))

theorem qf_nn {c d : X → ℝ} (hc : ∀ u, 0 ≤ c u) (hd : ∀ u, 0 ≤ d u) {T : Mat₂ hard M} (hT : Nn T) :
    Nn (qf hard c d T) :=
  Nn.smul (Nn.anti (Bm_nn hc) (Nn.anti (Bm_nn hd) hT)) (by
    have : (0 : ℂ) ≤ ((1 / 4 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
    simpa using this)

theorem Bm_add (c d : X → ℝ) : Bm hard (fun u => c u + d u) M = Bm hard c M + Bm hard d M := by
  rw [Bm, Bm, Bm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by push_cast; rw [add_smul]
theorem Bm_smul (r : ℝ) (c : X → ℝ) : Bm hard (fun u => r * c u) M = (r : ℂ) • Bm hard c M := by
  rw [Bm, Bm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by push_cast; rw [smul_smul]

theorem qf_add_left (c c' d : X → ℝ) (T : Mat₂ hard M) :
    qf hard (fun u => c u + c' u) d T = qf hard c d T + qf hard c' d T := by
  unfold qf antiComm
  rw [Bm_add, ← smul_add]
  congr 1
  noncomm_ring
theorem qf_add_right (c d d' : X → ℝ) (T : Mat₂ hard M) :
    qf hard c (fun u => d u + d' u) T = qf hard c d T + qf hard c d' T := by
  unfold qf antiComm
  rw [Bm_add, ← smul_add]
  congr 1
  noncomm_ring
theorem qf_smul (r s : ℝ) (c d : X → ℝ) (T : Mat₂ hard M) :
    qf hard (fun u => r * c u) (fun u => s * d u) T = ((r * s : ℝ) : ℂ) • qf hard c d T := by
  unfold qf antiComm
  rw [Bm_smul, Bm_smul]
  push_cast
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, smul_add, smul_smul]
  module
theorem qf_add_bond (c d : X → ℝ) (S T : Mat₂ hard M) :
    qf hard c d (S + T) = qf hard c d S + qf hard c d T := by
  unfold qf antiComm
  rw [← smul_add]
  congr 1
  noncomm_ring

theorem qf_mono {c d c' d' : X → ℝ} (hc : ∀ u, 0 ≤ c u) (hc' : ∀ u, c u ≤ c' u)
    (hd : ∀ u, 0 ≤ d u) (hd' : ∀ u, d u ≤ d' u) {T : Mat₂ hard M} (hT : Nn T) :
    Nn (qf hard c' d' T - qf hard c d T) := by
  have e₁ : c' = fun u => c u + (c' u - c u) := funext fun u => by ring
  have e₂ : d' = fun u => d u + (d' u - d u) := funext fun u => by ring
  have h : qf hard c' d' T - qf hard c d T = qf hard c (fun u => d' u - d u) T +
      qf hard (fun u => c' u - c u) d' T := by
    conv_lhs => rw [e₁, qf_add_left]
    conv_lhs => enter [1, 1]; rw [e₂, qf_add_right]
    abel
  rw [h]
  exact (qf_nn hc (fun u => sub_nonneg.mpr (hd' u)) hT).add
    (qf_nn (fun u => sub_nonneg.mpr (hc' u)) (fun u => (hd u).trans (hd' u)) hT)

/-! ### Traces -/

variable (w U v β) in
/-- The real trace against the two-copy Gibbs matrix. -/
def tr2 (O : Mat₂ hard M) : ℝ := (trace (e2 w U v β hard M * O)).re

theorem tr2_add (S T : Mat₂ hard M) : tr2 w U v β (S + T) = tr2 w U v β S + tr2 w U v β T := by
  rw [tr2, Matrix.mul_add, trace_add, Complex.add_re]; rfl
theorem tr2_sub (S T : Mat₂ hard M) : tr2 w U v β (S - T) = tr2 w U v β S - tr2 w U v β T := by
  rw [tr2, Matrix.mul_sub, trace_sub, Complex.sub_re]; rfl
theorem tr2_smul (r : ℝ) (T : Mat₂ hard M) : tr2 w U v β ((r : ℂ) • T) = r * tr2 w U v β T := by
  rw [tr2, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
theorem tr2_sum {ι : Type} (s : Finset ι) (T : ι → Mat₂ hard M) :
    tr2 w U v β (∑ i ∈ s, T i) = ∑ i ∈ s, tr2 w U v β (T i) := by
  rw [tr2, Finset.mul_sum, trace_sum, Complex.re_sum]; rfl

theorem e2_nn (h : Sys w U β) : Nn (e2 w U v β hard M) := fun p q => by
  rw [e2_entry]
  have hl (p q : Config hard) : 0 ≤ lift (eK w U v β hard) p q := by
    unfold lift
    split_ifs
    · exact eK_nn h _ _ _
    · exact le_rfl
  exact mul_nonneg (hl _ _) (hl _ _)

theorem tr2_nonneg (h : Sys w U β) {T : Mat₂ hard M} (hT : Nn T) : 0 ≤ tr2 w U v β T :=
  (Complex.le_def.mp ((e2_nn h).mul hT).trace).1
theorem tr2_mono (h : Sys w U β) {S T : Mat₂ hard M} (hT : Nn (T - S)) :
    tr2 w U v β S ≤ tr2 w U v β T := by
  have := tr2_nonneg (v := v) h hT
  rw [tr2_sub] at this
  linarith
theorem tr2_mono_folded (h : Sys w U β) {S T : Mat₂ hard M} (hT : Nn (cj hard M T - cj hard M S)) :
    tr2 w U v β S ≤ tr2 w U v β T := by
  rw [← map_sub] at hT
  have := (Complex.le_def.mp (folded_trace_nonneg (v := v) h hT)).1
  change 0 ≤ tr2 w U v β (T - S) at this
  rw [tr2_sub] at this
  linarith

/-! ### The exchange total changes by at most two along a hop -/

omit [DecidableEq X] in
theorem bv_off {x : X} {p q : Occ2 X} (h : Off x p q)
    (hd : |((p.1 x : ℝ) - (p.2 x : ℝ)) - ((q.1 x : ℝ) - (q.2 x : ℝ))| ≤ 1) :
    |bv (fun _ => 1) p - bv (fun _ => 1) q| ≤ 1 := by
  classical
  have e : bv (fun _ => 1) p - bv (fun _ => 1) q =
      ((p.1 x : ℝ) - (p.2 x : ℝ)) - ((q.1 x : ℝ) - (q.2 x : ℝ)) := by
    rw [bv, bv, ← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · ring
    · intro y _ hy
      obtain ⟨h₁, h₂⟩ := h y hy
      rw [h₁, h₂]
      ring
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [e]
  exact hd

theorem C_delta {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (C hard x) p q ≠ 0) :
    |bv (fun _ => 1) p - bv (fun _ => 1) q| ≤ 1 := by
  obtain ⟨a, b⟩ := C_local hq h
  refine bv_off a ?_
  unfold CMove at b
  split_ifs at b
  · rcases b with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;> rw [h₁, h₂, h₃, h₄] <;> norm_num
  · rw [← b.1, b.2]
    push_cast
    rw [show (p.1 x : ℝ) - q.2 x - (p.1 x + 1 - q.2 x) = -1 by ring]
    norm_num

theorem S_delta {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (S hard x) p q ≠ 0) :
    |bv (fun _ => 1) p - bv (fun _ => 1) q| ≤ 1 := by
  obtain ⟨a, b⟩ := S_local hq h
  refine bv_off a ?_
  unfold SMove at b
  split_ifs at b
  · rcases b with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;> rw [h₁, h₂, h₃, h₄] <;> norm_num
  · rw [← b.2, b.1]
    push_cast
    rw [show (q.1 x : ℝ) - p.2 x - (q.1 x - (p.2 x + 1)) = 1 by ring]
    norm_num

theorem hop_delta (x y : X) {p q : Sector₂ hard M} (h : cj hard M (mat hard M M (K2 hard x y)) p q ≠ 0) :
    |bv (fun _ => 1) (occ p) - bv (fun _ => 1) (occ q)| ≤ 2 := by
  rw [cj_K2, mat, ent_add] at h
  have tri {a b c : ℝ} (h₁ : |c - b| ≤ 1) (h₂ : |c - a| ≤ 1) : |a - b| ≤ 2 := by
    rw [abs_le] at *
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  by_cases h₁ : ent (Cd hard x * C hard y) (occ p) (occ q) = 0
  · rw [h₁, zero_add] at h
    obtain ⟨r, a, b⟩ := exists_mid h
    rw [Sd_adj] at a
    exact tri (S_delta (occ_good q) b) (S_delta (occ_good p) (star_ne_zero.mp a))
  · obtain ⟨r, a, b⟩ := exists_mid h₁
    rw [Cd_adj] at a
    exact tri (C_delta (occ_good q) b) (C_delta (occ_good p) (star_ne_zero.mp a))

theorem cj_K2_nn (x y : X) : Nn (cj hard M (mat hard M M (K2 hard x y))) := by
  rw [cj_K2]
  exact mat_nn (((Cd_pos x).mul (C_pos y)).add ((Sd_pos x).mul (S_pos y))) M

/-! ### Two entrywise bounds -/

variable (hard M) in
/-- The total exchange operator. -/
def Xm : Mat₂ hard M := Bm hard (fun _ => 1) M

/-- The midpoint square of the total exchange is at most the sandwiched bond plus the bond. -/
theorem tr2_mid_le (h : Sys w U β) (x y : X) :
    tr2 w U v β (qf hard (fun _ => 1) (fun _ => 1) (mat hard M M (K2 hard x y))) ≤
      tr2 w U v β (Xm hard M * mat hard M M (K2 hard x y) * Xm hard M) +
        tr2 w U v β (mat hard M M (K2 hard x y)) := by
  rw [← tr2_add]
  refine tr2_mono_folded h fun p q => ?_
  rw [Matrix.sub_apply, cj_qf, map_add, map_mul, map_mul, Xm, cj_Bm, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : cj hard M (mat hard M M (K2 hard x y)) p q = 0
  · simp [h0]
  · have hd := hop_delta x y h0
    set a := bv (fun _ => 1) (occ p)
    set b := bv (fun _ => 1) (occ q)
    have e : (a : ℂ) * cj hard M (mat hard M M (K2 hard x y)) p q * (b : ℂ) +
        cj hard M (mat hard M M (K2 hard x y)) p q -
        (((a + b) / 2 * ((a + b) / 2) : ℝ) : ℂ) * cj hard M (mat hard M M (K2 hard x y)) p q =
        ((1 - ((a - b) / 2) ^ 2 : ℝ) : ℂ) * cj hard M (mat hard M M (K2 hard x y)) p q := by
      push_cast
      ring
    rw [e]
    refine mul_nonneg (Complex.zero_le_real.mpr ?_) (cj_K2_nn x y p q)
    rw [abs_le] at hd
    nlinarith [hd.1, hd.2]

/-- The mixed midpoint with a partial exchange is at most a number weight. -/
theorem tr2_part_le (h : Sys w U β) {c : X → ℝ} (hc : ∀ u, 0 ≤ c u) (x y : X) :
    tr2 w U v β (qf hard c (fun _ => 1) (mat hard M M (K2 hard x y))) ≤
      M * tr2 w U v β ((1 / 2 : ℂ) • antiComm (Ym hard c M) (mat hard M M (K2 hard x y))) := by
  rw [← tr2_smul]
  refine tr2_mono_folded h fun p q => ?_
  rw [Matrix.sub_apply, cj_qf, map_smul, map_smul, map_antiComm, cj_Ym, Ym_eq, Matrix.smul_apply,
    Matrix.smul_apply, antiComm_diagonal, smul_eq_mul, smul_eq_mul]
  have e : ((M : ℝ) : ℂ) * (1 / 2 * (((yv c (occ p) : ℝ) : ℂ) + ((yv c (occ q) : ℝ) : ℂ)) *
      cj hard M (mat hard M M (K2 hard x y)) p q) -
      (((bv c (occ p) + bv c (occ q)) / 2 * ((bv (fun _ => 1) (occ p) + bv (fun _ => 1) (occ q)) / 2) :
        ℝ) : ℂ) * cj hard M (mat hard M M (K2 hard x y)) p q =
      (((M : ℝ) * ((yv c (occ p) + yv c (occ q)) / 2) - (bv c (occ p) + bv c (occ q)) / 2 *
        ((bv (fun _ => 1) (occ p) + bv (fun _ => 1) (occ q)) / 2) : ℝ) : ℂ) *
        cj hard M (mat hard M M (K2 hard x y)) p q := by
    push_cast
    ring
  have e' : ((M : ℝ) : ℂ) * (1 / 2 * ((((yv c (occ p) : ℝ) : ℂ) + ((yv c (occ q) : ℝ) : ℂ)) *
      cj hard M (mat hard M M (K2 hard x y)) p q)) = ((M : ℝ) : ℂ) * (1 / 2 * (((yv c (occ p) : ℝ) : ℂ) +
      ((yv c (occ q) : ℝ) : ℂ)) * cj hard M (mat hard M M (K2 hard x y)) p q) := by ring
  rw [e', e]
  refine mul_nonneg (Complex.zero_le_real.mpr ?_) (cj_K2_nn x y p q)
  have a₁ := abs_bv_le hc (occ p)
  have a₂ := abs_bv_le hc (occ q)
  have b₁ := abs_bv_le (fun _ => zero_le_one) (c := fun _ : X => (1 : ℝ)) (occ p)
  have b₂ := abs_bv_le (fun _ => zero_le_one) (c := fun _ : X => (1 : ℝ)) (occ q)
  rw [yv_one] at b₁ b₂
  have s₁ : |(bv c (occ p) + bv c (occ q)) / 2| ≤ (yv c (occ p) + yv c (occ q)) / 2 := by
    rw [abs_le] at *
    constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]
  have s₂ : |(bv (fun _ => 1) (occ p) + bv (fun _ => 1) (occ q)) / 2| ≤ (M : ℝ) := by
    rw [abs_le] at *
    constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]
  have := (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul s₁ s₂ (abs_nonneg _) ((abs_nonneg _).trans s₁)))
  linarith

end Bec.Soft

#print axioms Bec.Soft.tr2_mid_le
#print axioms Bec.Soft.tr2_part_le
