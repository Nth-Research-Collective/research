import NoiseWindows.State
import NoiseWindows.Series

/-!
# The steady response of a pointer

`z*_j = ∑_{m ≥ 0} q^m ζ^{m+1} / (1 + i B (m - λ_j))`. It solves the rotation equation, it is small
unless `λ_j` is close to an integer `m ≥ 0`, and near an integer its modulus is close to one.
-/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J]

section defs
variable (c0 c1 : ℝ) (p : ℕ)

/-- `L = c₀ r/g`. -/
def Lc (S : St J) : ℝ := c0 * (rr S * (gg S)⁻¹)
/-- `B = c₁ (r/g)^p`. The relaxation rate of a pointer, relative to the clock, is `κ = 1/B`. -/
def Bc (S : St J) : ℝ := c1 * (rr S * (gg S)⁻¹) ^ p
/-- `q = 1 - 1/L`. -/
def qc (S : St J) : ℝ := 1 - c0⁻¹ * (gg S * (rr S)⁻¹)
/-- `v = q ζ`. -/
def vc (S : St J) : ℂ := (qc c0 S : ℂ) * zeta S
/-- `1/(1 + i β)`. -/
def rsp (β : ℝ) : ℂ := (((1 + β ^ 2)⁻¹ : ℝ) : ℂ) + (-I) * ((β * (1 + β ^ 2)⁻¹ : ℝ) : ℂ)
/-- `β = B (m - λ_j)`. -/
def beta (j : J) (m : ℕ) (S : St J) : ℝ := Bc c1 p S * (m - lam j S)
/-- The `m`-th harmonic of the steady response. -/
def Ft (j : J) (m : ℕ) (S : St J) : ℂ := zeta S * (vc c0 S ^ m * rsp (beta c1 p j m S))
/-- The steady response. -/
def zst (j : J) (S : St J) : ℂ := ∑' m, Ft c0 c1 p j m S
/-- The forcing `γ = ζ/(1 - q ζ)`. -/
def gam (S : St J) : ℂ := zeta S * (1 - vc c0 S)⁻¹

end defs

/-! ### The scalar response -/

lemma rsp_mul (β : ℝ) : rsp β * (1 + I * β) = 1 := by
  have h : (1 + (β : ℂ) ^ 2) ≠ 0 := by
    have : (1 + β ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  unfold rsp; push_cast; field_simp; ring_nf; rw [I_sq]; ring

lemma rsp_eq (β : ℝ) : rsp β = (1 + I * β)⁻¹ := eq_inv_of_mul_eq_one_left (rsp_mul β)

lemma norm_den (β : ℝ) : ‖1 + I * (β : ℂ)‖ ^ 2 = 1 + β ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, mul_comm I]
  have := Complex.normSq_add_mul_I 1 β
  simpa using this

lemma norm_rsp_le_one (β : ℝ) : ‖rsp β‖ ≤ 1 := by
  rw [rsp_eq, norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  nlinarith [norm_den β, norm_nonneg (1 + I * (β : ℂ)), sq_nonneg β]

lemma norm_rsp_mul_le (β : ℝ) : ‖rsp β‖ * |β| ≤ 1 := by
  rw [rsp_eq, norm_inv]
  have h := norm_den β
  have h0 : 0 < ‖1 + I * (β : ℂ)‖ := by
    rcases (norm_nonneg (1 + I * (β : ℂ))).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h; nlinarith [sq_nonneg β]
  rw [inv_mul_le_iff₀ h0, mul_one]
  exact abs_le_of_sq_le_sq (by linarith) h0.le

lemma norm_rsp_sub_one_le (β : ℝ) : ‖rsp β - 1‖ ≤ |β| := by
  have : rsp β - 1 = -(I * β) * rsp β := by linear_combination rsp_mul β
  rw [this, norm_mul]
  calc ‖-(I * (β : ℂ))‖ * ‖rsp β‖ ≤ ‖-(I * (β : ℂ))‖ * 1 := by gcongr; exact norm_rsp_le_one β
    _ = |β| := by simp

/-! ### Elementary bounds -/

section bounds
variable {c0 c1 : ℝ} {p : ℕ} (h0 : 2 ≤ c0) (h1 : 1 ≤ c1)

lemma one_le_ratio (S : St J) : 1 ≤ rr S * (gg S)⁻¹ := by
  have := gg_pos S
  rw [← div_eq_mul_inv, le_div_iff₀ this]; linarith [gg_le_rr S]

include h0 in
lemma Lc_ge (S : St J) : 2 ≤ Lc c0 S := by
  have := one_le_ratio S; unfold Lc; nlinarith

include h1 in
lemma one_le_Bc (S : St J) : 1 ≤ Bc c1 p S := by
  have := one_le_pow₀ (one_le_ratio S) (n := p); unfold Bc; nlinarith

include h0 in
lemma qc_eq (S : St J) : qc c0 S = 1 - (Lc c0 S)⁻¹ := by
  have := gg_pos S; have := rr_pos S
  unfold qc Lc; field_simp

include h0 in
lemma qc_mem (S : St J) : 1 / 2 ≤ qc c0 S ∧ qc c0 S < 1 := by
  rw [qc_eq h0]
  have h := Lc_ge h0 S
  have h2 : (Lc c0 S)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h
  exact ⟨by linarith, by linarith [inv_pos.2 (by linarith : 0 < Lc c0 S)]⟩

include h0 in
lemma norm_vc_le (S : St J) : ‖vc c0 S‖ ≤ qc c0 S := by
  have hq := qc_mem h0 S
  rw [vc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_zeta_le S, norm_nonneg (zeta S)]

include h0 in
lemma qc_le (S : St J) : qc c0 S ≤ 1 - (c0 * rr S)⁻¹ := by
  have h2 := rr_pos S
  have h3 := one_le_gg S
  unfold qc
  have : (c0 * rr S)⁻¹ = c0⁻¹ * (1 * (rr S)⁻¹) := by rw [mul_inv]; ring
  rw [this]
  have : 0 < c0⁻¹ := by positivity
  gcongr

/-- `∑ q^m = L`. -/
lemma sum_qc (h0 : 2 ≤ c0) (S : St J) : HasSum (fun m => qc c0 S ^ m) (Lc c0 S) := by
  have h := qc_mem h0 S
  have := hasSum_geometric_of_lt_one (by linarith : 0 ≤ qc c0 S) h.2
  rwa [qc_eq h0, sub_sub_cancel, inv_inv, ← qc_eq h0] at this

include h0 in
lemma norm_Ft_le (j : J) (m : ℕ) (S : St J) :
    ‖Ft c0 c1 p j m S‖ ≤ qc c0 S ^ m * ‖rsp (beta c1 p j m S)‖ := by
  have hq := qc_mem h0 S
  rw [Ft, norm_mul, norm_mul, norm_pow]
  calc ‖zeta S‖ * (‖vc c0 S‖ ^ m * ‖rsp (beta c1 p j m S)‖)
      ≤ 1 * (qc c0 S ^ m * ‖rsp (beta c1 p j m S)‖) := by
        gcongr
        · exact norm_zeta_le S
        · exact norm_vc_le h0 S
    _ = _ := one_mul _

include h0 in
lemma norm_Ft_le' (j : J) (m : ℕ) (S : St J) : ‖Ft c0 c1 p j m S‖ ≤ qc c0 S ^ m := by
  have hq := qc_mem h0 S
  have : 0 ≤ qc c0 S ^ m := pow_nonneg (by linarith) m
  exact (norm_Ft_le h0 j m S).trans (mul_le_of_le_one_right this (norm_rsp_le_one _))

include h0 in
lemma summable_Ft (j : J) (S : St J) : Summable fun m => Ft c0 c1 p j m S :=
  Summable.of_norm_bounded (sum_qc h0 S).summable fun m => norm_Ft_le' h0 j m S

include h0 in
/-- `|z*| ≤ L`. -/
lemma norm_zst_le (j : J) (S : St J) : ‖zst c0 c1 p j S‖ ≤ Lc c0 S :=
  tsum_of_norm_bounded (sum_qc h0 S) fun m => norm_Ft_le' h0 j m S

include h0 h1 in
/-- Off resonance the steady response is small. -/
lemma norm_zst_off (j : J) (S : St J) {η : ℝ} (hη : 0 < η) (h : ∀ m : ℕ, η ≤ |m - lam j S|) :
    ‖zst c0 c1 p j S‖ ≤ Lc c0 S / (Bc c1 p S * η) := by
  have hB := one_le_Bc (p := p) h1 S
  have hBη : 0 < Bc c1 p S * η := by positivity
  have hs := (sum_qc h0 S).div_const (Bc c1 p S * η)
  refine tsum_of_norm_bounded hs fun m => (norm_Ft_le h0 j m S).trans ?_
  have hq := qc_mem h0 S
  have hq0 : 0 ≤ qc c0 S ^ m := pow_nonneg (by linarith) m
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hq0
  have h2 := norm_rsp_mul_le (beta c1 p j m S)
  have h3 : Bc c1 p S * η ≤ |beta c1 p j m S| := by
    rw [beta, abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left (h m) (by linarith)
  rw [← one_div, le_div_iff₀ hBη]
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans h2

include h0 h1 in
/-- Near an integer `m₀` the steady response is close to its resonant harmonic. -/
lemma norm_zst_sub_le (j : J) (S : St J) (m₀ : ℕ) (h : |m₀ - lam j S| ≤ 1 / 2) :
    ‖zst c0 c1 p j S - zeta S * vc c0 S ^ m₀‖
      ≤ Bc c1 p S * |m₀ - lam j S| + 2 * Lc c0 S / Bc c1 p S := by
  classical
  have hB := one_le_Bc (p := p) h1 S
  have hsum := summable_Ft (c1 := c1) (p := p) h0 j S
  have hq := qc_mem h0 S
  have e : zst c0 c1 p j S - zeta S * vc c0 S ^ m₀
      = (Ft c0 c1 p j m₀ S - zeta S * vc c0 S ^ m₀) + ∑' m, if m = m₀ then 0 else Ft c0 c1 p j m S := by
    rw [zst, hsum.tsum_eq_add_tsum_ite m₀]; ring
  rw [e]
  refine norm_add_le_of_le ?_ ?_
  · have : Ft c0 c1 p j m₀ S - zeta S * vc c0 S ^ m₀
        = (zeta S * vc c0 S ^ m₀) * (rsp (beta c1 p j m₀ S) - 1) := by unfold Ft; ring
    rw [this, norm_mul]
    have hv : ‖zeta S * vc c0 S ^ m₀‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      have : ‖vc c0 S‖ ≤ 1 := (norm_vc_le h0 S).trans hq.2.le
      exact mul_le_one₀ (norm_zeta_le S) (by positivity) (pow_le_one₀ (norm_nonneg _) this)
    calc _ ≤ 1 * |beta c1 p j m₀ S| := by gcongr; exact norm_rsp_sub_one_le _
      _ = _ := by rw [one_mul, beta, abs_mul, abs_of_pos (by linarith)]
  · have hs := (sum_qc h0 S).mul_left (2 / Bc c1 p S)
    have : 2 * Lc c0 S / Bc c1 p S = 2 / Bc c1 p S * Lc c0 S := by ring
    rw [this]
    refine tsum_of_norm_bounded hs fun m => ?_
    have hq0 : 0 ≤ qc c0 S ^ m := pow_nonneg (by linarith) m
    split_ifs with hm
    · simp; positivity
    · refine (norm_Ft_le h0 j m S).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hq0
      have h2 := norm_rsp_mul_le (beta c1 p j m S)
      have h4 : (1 : ℝ) ≤ |(m : ℝ) - m₀| := by
        have : (1 : ℤ) ≤ |(m : ℤ) - m₀| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hm))
        exact_mod_cast this
      have h5 : 1 / 2 ≤ |(m : ℝ) - lam j S| := by
        have : |(m : ℝ) - m₀| ≤ |(m : ℝ) - lam j S| + |m₀ - lam j S| := by
          have := abs_sub_le (m : ℝ) (lam j S) m₀; rwa [abs_sub_comm (lam j S) (m₀ : ℝ)] at this
        linarith
      have h3 : Bc c1 p S * (1 / 2) ≤ |beta c1 p j m S| := by
        rw [beta, abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left h5 (by linarith)
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (rsp (beta c1 p j m S)))]

include h0 in
/-- Lower bound for the modulus of the resonant harmonic. -/
lemma resonant_ge (S : St J) (m : ℕ) :
    1 - m * (Lc c0 S)⁻¹ - (m + 1) * (gg S)⁻¹ ≤ ‖zeta S * vc c0 S ^ m‖ := by
  have hq := qc_mem h0 S
  have hz := norm_zeta S
  have hg0 : 0 < (gg S)⁻¹ := inv_pos.2 (gg_pos S)
  have hg1 : (gg S)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_gg S)
  have e : ‖zeta S * vc c0 S ^ m‖ = qc c0 S ^ m * ‖zeta S‖ ^ (m + 1) := by
    rw [norm_mul, norm_pow, vc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
  have b1 : 1 - m * (Lc c0 S)⁻¹ ≤ qc c0 S ^ m := by
    have := one_add_mul_le_pow (a := -(Lc c0 S)⁻¹) (by rw [qc_eq h0] at hq; linarith) m
    rw [← sub_eq_add_neg, ← qc_eq h0] at this
    linarith
  have b2 : 1 - (m + 1) * (gg S)⁻¹ ≤ ‖zeta S‖ ^ (m + 1) := by
    have := one_add_mul_le_pow (a := -(gg S)⁻¹) (by linarith) (m + 1)
    rw [← sub_eq_add_neg, ← hz] at this; push_cast at this
    linarith
  have b3 : qc c0 S ^ m ≤ 1 := pow_le_one₀ (by linarith) hq.2.le
  have b4 : ‖zeta S‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_zeta_le S)
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b4)]

end bounds

/-! ### Polynomially bounded two-jets -/

section jets
variable {c0 c1 : ℝ} {p : ℕ}

lemma PB_ratio : PB rr (fun S : St J => rr S * (gg S)⁻¹) := PB_rr.mul one_le_rr PB_ginv

lemma PB_Bc : PB rr (Bc (J := J) c1 p) :=
  (PB.const c1).mul one_le_rr (PB_ratio.pow one_le_rr p)

lemma PB_Lc : PB rr (Lc (J := J) c0) := (PB.const c0).mul one_le_rr PB_ratio

lemma PB_qc : PB rr (qc (J := J) c0) := by
  have h := (PB.const (r := rr (J := J)) (-c0⁻¹)).mul one_le_rr (PB_gg.mul one_le_rr PB_rinv)
  have := (PB.const (r := rr (J := J)) (1 : ℝ)).add one_le_rr h
  convert this using 2; unfold qc; ring

lemma PB_vc : PB rr (vc (J := J) c0) := (PB_of_real PB_qc).mul one_le_rr PB_zeta

/-- The two-jet of `rsp ∘ F`. -/
lemma JB_rsp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {F : D → ℝ}
    (hF : ContDiff ℝ 2 F) (S : D) {a : ℝ} (ha : 1 ≤ a) (h1 : ‖fderiv ℝ F S‖ ≤ a)
    (h2 : ‖fderiv ℝ (fderiv ℝ F) S‖ ≤ a) :
    ContDiff ℝ 2 (fun S => rsp (F S)) ∧ JB (fun S => rsp (F S)) S 2 (4 * a) (16 * a ^ 2) := by
  have hp : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := fun t => by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 + t ^ 2)⁻¹) (-(2 * t) / (1 + t ^ 2) ^ 2) t :=
    fun t => (hd t).inv (hp t).ne'
  have d2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(2 * t) / (1 + t ^ 2) ^ 2)
      ((6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3) t := fun t => by
    have h0 := (hp t).ne'
    have := (((hasDerivAt_id t).const_mul 2).neg).div ((hd t).pow 2) (pow_ne_zero 2 h0)
    refine HasDerivAt.congr_deriv
      (show HasDerivAt (fun t : ℝ => -(2 * t) / (1 + t ^ 2) ^ 2) _ t from this) ?_
    simp [id]; field_simp; ring
  have d3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * (1 + t ^ 2)⁻¹) ((1 - t ^ 2) / (1 + t ^ 2) ^ 2) t :=
    fun t => by
    have h0 := (hp t).ne'
    refine ((hasDerivAt_id t).mul (d1 t)).congr_deriv ?_
    simp [id]; field_simp; ring
  have d4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
      ((2 * t ^ 3 - 6 * t) / (1 + t ^ 2) ^ 3) t := fun t => by
    have h0 := (hp t).ne'
    have := (((hasDerivAt_pow 2 t).const_sub 1)).div ((hd t).pow 2) (pow_ne_zero 2 h0)
    refine HasDerivAt.congr_deriv
      (show HasDerivAt (fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2) ^ 2) _ t from this) ?_
    simp; field_simp; ring
  have t2 : ∀ t : ℝ, |t| ≤ 1 + t ^ 2 := fun t => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  have b0 : ∀ t : ℝ, |(1 + t ^ 2)⁻¹| ≤ 1 := fun t => by
    rw [abs_of_pos (inv_pos.2 (hp t))]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have b0' : ∀ t : ℝ, |t * (1 + t ^ 2)⁻¹| ≤ 1 := fun t => by
    rw [abs_mul, abs_of_pos (inv_pos.2 (hp t)), ← div_eq_mul_inv, div_le_one (hp t)]; exact t2 t
  have b1 : ∀ t : ℝ, |-(2 * t) / (1 + t ^ 2) ^ 2| ≤ 2 := fun t => by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (pow_pos (hp t) 2), div_le_iff₀ (pow_pos (hp t) 2)]
    have := t2 t; simp; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have b1' : ∀ t : ℝ, |(1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤ 2 := fun t => by
    rw [abs_div, abs_of_pos (pow_pos (hp t) 2), div_le_iff₀ (pow_pos (hp t) 2), abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have b2 : ∀ t : ℝ, |(6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3| ≤ 6 := fun t => by
    rw [abs_div, abs_of_pos (pow_pos (hp t) 3), div_le_iff₀ (pow_pos (hp t) 3), abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3)]
  have b2' : ∀ t : ℝ, |(2 * t ^ 3 - 6 * t) / (1 + t ^ 2) ^ 3| ≤ 6 := fun t => by
    rw [abs_div, abs_of_pos (pow_pos (hp t) 3), div_le_iff₀ (pow_pos (hp t) 3), abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3), sq_nonneg (t + 1),
      sq_nonneg (t - 1), sq_nonneg (t ^ 2 + t), sq_nonneg (t ^ 2 - t)]
  have c1 : ContDiff ℝ 2 (fun S => (1 + F S ^ 2)⁻¹) :=
    (contDiff_const.add (hF.pow 2)).inv fun S => (hp _).ne'
  have c2 : ContDiff ℝ 2 (fun S => F S * (1 + F S ^ 2)⁻¹) := hF.mul c1
  have j1 := (JB.comp hF (g := fun t => (1 + t ^ 2)⁻¹) (g1 := fun t => -(2 * t) / (1 + t ^ 2) ^ 2)
    (g2 := fun t => (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3) (fun S => d1 _) (fun S => d2 _) S h1 h2).clm
    c1 ofRealCLM
  have j2 := (JB.comp hF (g := fun t => t * (1 + t ^ 2)⁻¹) (g1 := fun t => (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
    (g2 := fun t => (2 * t ^ 3 - 6 * t) / (1 + t ^ 2) ^ 3) (fun S => d3 _) (fun S => d4 _) S h1 h2).clm
    c2 ((-I) • ofRealCLM)
  have n1 : ‖ofRealCLM‖ = 1 := ofRealCLM_norm
  have n2 : ‖(-I) • ofRealCLM‖ = 1 := by rw [norm_smul, n1]; simp
  rw [n1] at j1; rw [n2] at j2
  have C1 : ContDiff ℝ 2 (fun S => ofRealCLM ((1 + F S ^ 2)⁻¹)) := ofRealCLM.contDiff.comp c1
  have C2 : ContDiff ℝ 2 (fun S => ((-I) • ofRealCLM) (F S * (1 + F S ^ 2)⁻¹)) :=
    ((-I) • ofRealCLM).contDiff.comp c2
  have ha0 : 0 ≤ a := by linarith
  have ha2 : a ≤ a ^ 2 := by nlinarith
  refine ⟨C1.add C2, (j1.add C1 C2 j2).mono ?_ ?_ ?_⟩
  · linarith [b0 (F S), b0' (F S)]
  · nlinarith [mul_le_mul_of_nonneg_right (b1 (F S)) ha0, mul_le_mul_of_nonneg_right (b1' (F S)) ha0]
  · nlinarith [mul_le_mul_of_nonneg_right (b1 (F S)) ha0, mul_le_mul_of_nonneg_right (b1' (F S)) ha0,
      mul_le_mul_of_nonneg_right (b2 (F S)) (sq_nonneg a),
      mul_le_mul_of_nonneg_right (b2' (F S)) (sq_nonneg a)]

/-- The numerical bounds used for the harmonics. -/
lemma jet_arith {a n m Q : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hm : 0 ≤ m) (hmn : m ≤ n) (hQ : 0 ≤ Q) :
    1 * (Q * 2) ≤ 58 * a ^ 3 * (n ^ 2 * Q) ∧
    1 * (Q * (4 * (n * a)) + 2 * a * m * Q * 2) + a * (Q * 2) ≤ 58 * a ^ 3 * (n ^ 2 * Q) ∧
    1 * (Q * (16 * (n * a) ^ 2) + 2 * (2 * a * m * Q * (4 * (n * a))) + 4 * a ^ 2 * m ^ 2 * Q * 2)
      + 2 * (a * (Q * (4 * (n * a)) + 2 * a * m * Q * 2)) + a * (Q * 2)
        ≤ 58 * a ^ 3 * (n ^ 2 * Q) := by
  have h1 : 1 ≤ a ^ 3 * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hn)
  have h2 : a * 1 ≤ a ^ 3 * n ^ 2 :=
    mul_le_mul (le_self_pow₀ ha (by norm_num)) (one_le_pow₀ hn) zero_le_one (by positivity)
  have h3 : a * n ≤ a ^ 3 * n ^ 2 :=
    mul_le_mul (le_self_pow₀ ha (by norm_num)) (le_self_pow₀ hn (by norm_num)) (by linarith)
      (by positivity)
  have h4 : a ^ 2 * n ≤ a ^ 3 * n ^ 2 :=
    mul_le_mul (pow_le_pow_right₀ ha (by norm_num)) (le_self_pow₀ hn (by norm_num)) (by linarith)
      (by positivity)
  have h5 : a ^ 2 * n ^ 2 ≤ a ^ 3 * n ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by norm_num)) (by positivity)
  have m1 : a * m ≤ a * n := by gcongr
  have m2 : a ^ 2 * n * m ≤ a ^ 2 * n * n := by gcongr
  have m3 : a ^ 2 * m ^ 2 ≤ a ^ 2 * n ^ 2 := by gcongr
  have m4 : a ^ 2 * m ≤ a ^ 2 * n := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · calc 1 * (Q * 2) = Q * 2 := by ring
      _ ≤ Q * (58 * (a ^ 3 * n ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  · calc _ = Q * (4 * (a * n) + 4 * (a * m) + 2 * (a * 1)) := by ring
      _ ≤ Q * (58 * (a ^ 3 * n ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  · calc _ = Q * (16 * (a ^ 2 * n ^ 2) + 16 * (a ^ 2 * n * m) + 8 * (a ^ 2 * m ^ 2)
            + 8 * (a ^ 2 * n) + 8 * (a ^ 2 * m) + 2 * (a * 1)) := by ring
      _ ≤ Q * (58 * (a ^ 3 * n ^ 2)) := by
          have : a ^ 2 * n * n = a ^ 2 * n ^ 2 := by ring
          gcongr; linarith
      _ = _ := by ring

/-- The steady response is `C²` with polynomially bounded two-jet, and may be differentiated
term by term. -/
theorem PB_zst (h0 : 2 ≤ c0) (j : J) : PB rr (zst (J := J) c0 c1 p j) ∧
    (∀ m, ContDiff ℝ 2 (Ft (J := J) c0 c1 p j m)) ∧
    (∀ S : St J, Summable fun m => fderiv ℝ (Ft c0 c1 p j m) S) ∧
    ∀ S, HasFDerivAt (zst (J := J) c0 c1 p j) (∑' m, fderiv ℝ (Ft c0 c1 p j m) S) S := by
  obtain ⟨dz, C1, K1, hC1, H1⟩ := PB_zeta (J := J)
  obtain ⟨dv, C2, K2, hC2, H2⟩ := PB_vc (J := J) (c0 := c0)
  obtain ⟨dB, C3, K3, hC3, H3⟩ := PB_Bc (J := J) (c1 := c1) (p := p)
  obtain ⟨dl, C4, K4, hC4, H4⟩ := (PB_Bc (J := J) (c1 := c1) (p := p)).mul one_le_rr (PB_lam j)
  set C := 1 + C1 + C2 + C3 + C4 with hC
  set K := K1 + K2 + K3 + K4 with hK
  have hCp : 1 ≤ C := by linarith
  have B1 : ∀ S : St J, C1 * rr S ^ K1 ≤ C * rr S ^ K :=
    bump one_le_rr hC1 (by linarith) (by omega)
  have B2 : ∀ S : St J, C2 * rr S ^ K2 ≤ C * rr S ^ K :=
    bump one_le_rr hC2 (by linarith) (by omega)
  have B3 : ∀ S : St J, C3 * rr S ^ K3 ≤ C * rr S ^ K :=
    bump one_le_rr hC3 (by linarith) (by omega)
  have B4 : ∀ S : St J, C4 * rr S ^ K4 ≤ C * rr S ^ K :=
    bump one_le_rr hC4 (by linarith) (by omega)
  have hA : ∀ S : St J, 1 ≤ C * rr S ^ K := fun S => by
    have := one_le_pow₀ (one_le_rr S) (n := K); nlinarith
  have ebeta : ∀ m, beta (J := J) c1 p j m
      = fun S => ((m : ℝ) • ContinuousLinearMap.id ℝ ℝ) (Bc c1 p S)
          + ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (Bc c1 p S * lam j S) := by
    intro m; funext S; simp [beta]; ring
  have dbeta : ∀ m, ContDiff ℝ 2 (beta (J := J) c1 p j m) := by
    intro m; rw [ebeta]
    exact (((m : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.comp dB).add
      (((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.comp dl)
  have jbeta : ∀ m S, ‖fderiv ℝ (beta (J := J) c1 p j m) S‖ ≤ (m + 1) * (C * rr S ^ K) ∧
      ‖fderiv ℝ (fderiv ℝ (beta (J := J) c1 p j m)) S‖ ≤ (m + 1) * (C * rr S ^ K) := by
    intro m S
    have q1 := (H3 S).clm dB ((m : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    have q2 := (H4 S).clm dl ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    have n1 : ‖(m : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ m := by
      rw [norm_smul]; simp
    have n2 : ‖(-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by rw [norm_smul]; simp
    have q := q1.add (((m : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.comp dB)
      (((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.comp dl) q2
    change JB (fun S => ((m : ℝ) • ContinuousLinearMap.id ℝ ℝ) (Bc c1 p S)
      + ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (Bc c1 p S * lam j S)) S _ _ _ at q
    rw [← ebeta m] at q
    have hr := rr_pos S
    have e1 : ‖(m : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ * (C3 * rr S ^ K3) ≤ m * (C * rr S ^ K) :=
      mul_le_mul n1 (B3 S) (by positivity) (by positivity)
    have e2 : ‖(-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ * (C4 * rr S ^ K4) ≤ 1 * (C * rr S ^ K) :=
      mul_le_mul n2 (B4 S) (by positivity) (by positivity)
    exact ⟨q.h1.trans (by linarith), q.h2.trans (by linarith)⟩
  have jr : ∀ m S, ContDiff ℝ 2 (fun S : St J => rsp (beta c1 p j m S)) ∧
      JB (fun S : St J => rsp (beta c1 p j m S)) S 2 (4 * ((m + 1) * (C * rr S ^ K)))
        (16 * ((m + 1) * (C * rr S ^ K)) ^ 2) := fun m S =>
    JB_rsp (dbeta m) S (by have := hA S; nlinarith [Nat.cast_nonneg (α := ℝ) m]) (jbeta m S).1
      (jbeta m S).2
  have dF : ∀ m, ContDiff ℝ 2 (Ft (J := J) c0 c1 p j m) := fun m =>
    dz.mul ((dv.pow m).mul (jr m 0).1)
  have hmain : ∀ m S, JB (Ft (J := J) c0 c1 p j m) S
      (58 * C ^ 3 * rr S ^ (3 * K) * (((m : ℝ) + 1) ^ 2 * (1 - (c0 * rr S)⁻¹) ^ m))
      (58 * C ^ 3 * rr S ^ (3 * K) * (((m : ℝ) + 1) ^ 2 * (1 - (c0 * rr S)⁻¹) ^ m))
      (58 * C ^ 3 * rr S ^ (3 * K) * (((m : ℝ) + 1) ^ 2 * (1 - (c0 * rr S)⁻¹) ^ m)) := by
    intro m S
    have hq := qc_mem h0 S
    have hqb := qc_le h0 S
    set q := 1 - (c0 * rr S)⁻¹ with hqdef
    set a := C * rr S ^ K with ha
    have ha1 : 1 ≤ a := hA S
    have jv : JB (vc c0) S q a a :=
      ⟨(norm_vc_le h0 S).trans hqb, (H2 S).h1.trans (B2 S), (H2 S).h2.trans (B2 S)⟩
    have jg := JB.geom dv (hq.1.trans hqb) ha1 jv m
    have jz : JB zeta S 1 a a :=
      ⟨norm_zeta_le S, (H1 S).h1.trans (B1 S), (H1 S).h2.trans (B1 S)⟩
    have j1 := jg.mul (dv.pow m) (jr m S).1 (jr m S).2
    have j2 := jz.mul dz ((dv.pow m).mul (jr m S).1) j1
    have hqm : 0 ≤ q ^ m := pow_nonneg (by linarith [hq.1]) m
    have e : 58 * C ^ 3 * rr S ^ (3 * K) * (((m : ℝ) + 1) ^ 2 * q ^ m)
        = 58 * a ^ 3 * (((m : ℝ) + 1) ^ 2 * q ^ m) := by rw [ha]; ring
    rw [e]
    set n : ℝ := (m : ℝ) + 1 with hn
    have hn1 : 1 ≤ n := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    have hmn : (m : ℝ) ≤ n := by linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ha0 : 0 ≤ a := by linarith
    obtain ⟨i0, i1, i2⟩ := jet_arith ha1 hn1 hm0 hmn hqm
    exact j2.mono i0 i1 i2
  have := PB_tsum one_le_rr rr_le_norm dF (C := 58 * C ^ 3) (c := c0) (K := 3 * K) (by positivity)
    (by linarith) hmain
  exact ⟨this.1, dF, this.2⟩

end jets

/-! ### The rotation equation -/

section rot
variable {c0 c1 : ℝ} {p : ℕ} [DecidableEq J]

lemma Bc_rotC (S : St J) (θ : ℝ) : Bc c1 p (rotC S θ) = Bc c1 p S := by
  unfold Bc; rw [rr_rotC, gg_rotC]

lemma qc_rotC (S : St J) (θ : ℝ) : qc c0 (rotC S θ) = qc c0 S := by
  unfold qc; rw [rr_rotC, gg_rotC]

lemma Ft_rotC (j : J) (m : ℕ) (S : St J) (θ : ℝ) :
    Ft c0 c1 p j m (rotC S θ) = exp (I * (m + 1) * θ) * Ft c0 c1 p j m S := by
  have hb : beta c1 p j m (rotC S θ) = beta c1 p j m S := by unfold beta; rw [Bc_rotC, lam_rotC]
  have he : exp (I * (m + 1) * θ) = exp (I * θ) * exp (I * θ) ^ m := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  unfold Ft vc; rw [hb, qc_rotC, zeta_rotC, he]; ring

/-- **Rotation equation.** `∂_rot z* = (i(1+λ) - κ) z* + κ γ` with `κ = 1/B`. -/
theorem zst_rot (h0 : 2 ≤ c0) (h1 : 1 ≤ c1) (j : J) (S : St J) :
    fderiv ℝ (zst c0 c1 p j) S (rotV S)
      = (I * (1 + lam j S) - (Bc c1 p S : ℂ)⁻¹) * zst c0 c1 p j S
        + (Bc c1 p S : ℂ)⁻¹ * gam c0 S := by
  obtain ⟨-, dF, hs1, hd⟩ := PB_zst (J := J) (c1 := c1) (p := p) h0 j
  have hB : (Bc c1 p S : ℂ) ≠ 0 := by
    have := one_le_Bc (p := p) h1 S; exact_mod_cast (by linarith : Bc c1 p S ≠ 0)
  have hsum := summable_Ft (c1 := c1) (p := p) h0 j S
  -- the geometric series for `γ`
  have hv : ‖vc c0 S‖ < 1 := (norm_vc_le h0 S).trans_lt (qc_mem h0 S).2
  have hgeo : HasSum (fun m => zeta S * vc c0 S ^ m) (gam c0 S) :=
    (hasSum_geometric_of_norm_lt_one hv).mul_left _
  -- termwise identity
  have hterm : ∀ m, fderiv ℝ (Ft c0 c1 p j m) S (rotV S)
      = (I * (1 + lam j S) - (Bc c1 p S : ℂ)⁻¹) * Ft c0 c1 p j m S
        + (Bc c1 p S : ℂ)⁻¹ * (zeta S * vc c0 S ^ m) := by
    intro m
    rw [fderiv_rot ((dF m).differentiable (by norm_num)) S (w := I * (m + 1)) (Ft_rotC j m S)]
    have hr := rsp_mul (beta c1 p j m S)
    have hb : (beta c1 p j m S : ℂ) = Bc c1 p S * (m - lam j S) := by unfold beta; push_cast; ring
    rw [hb] at hr
    have h2 : (Bc c1 p S : ℂ)⁻¹ * Bc c1 p S = 1 := inv_mul_cancel₀ hB
    unfold Ft
    linear_combination (zeta S * vc c0 S ^ m * (Bc c1 p S : ℂ)⁻¹) * hr
      - (I * (m - lam j S) * zeta S * vc c0 S ^ m * rsp (beta c1 p j m S)) * h2
  -- sum up
  have hs2 : HasSum (fun m => fderiv ℝ (Ft c0 c1 p j m) S (rotV S))
      ((I * (1 + lam j S) - (Bc c1 p S : ℂ)⁻¹) * zst c0 c1 p j S
        + (Bc c1 p S : ℂ)⁻¹ * gam c0 S) := by
    simp_rw [hterm]
    exact (hsum.hasSum.mul_left _).add (hgeo.mul_left _)
  rw [(hd S).fderiv]
  have := ((hs1 S).hasSum.mapL (ContinuousLinearMap.apply ℝ ℂ (rotV S)))
  exact this.unique hs2

end rot

end NoiseWindows
