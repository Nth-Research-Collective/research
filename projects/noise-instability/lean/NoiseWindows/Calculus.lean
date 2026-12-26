import Mathlib

/-!
# The generator of `dS = b(S) dt + σ dB` and its product and chain rules

`gen b s F S = DF(S)[b(S)] + (s/2) ΔF(S)`, where `s = σ²`.
-/

open scoped BigOperators

noncomputable section

namespace NoiseWindows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Euclidean space `ℝ^ι`. -/
abbrev Eu (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

/-- The `i`-th coordinate vector. -/
def e (i : ι) : Eu ι := EuclideanSpace.single i 1

/-- Partial derivative. -/
def pd (i : ι) (F : Eu ι → V) (S : Eu ι) : V := fderiv ℝ F S (e i)

/-- The Laplacian as the sum of pure second derivatives. -/
def lap (F : Eu ι → V) (S : Eu ι) : V := ∑ i, pd i (pd i F) S

/-- The generator of `dS = b(S) dt + σ dB`, with `s = σ²`. -/
def gen (b : Eu ι → Eu ι) (s : ℝ) (F : Eu ι → V) (S : Eu ι) : V :=
  fderiv ℝ F S (b S) + (s / 2) • lap F S

lemma norm_e (i : ι) : ‖e i‖ = 1 := by simp [e]

lemma _root_.ContDiff.pd {F : Eu ι → V} (hF : ContDiff ℝ 2 F) (i : ι) : ContDiff ℝ 1 (pd i F) :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma diff_of {F : Eu ι → V} (hF : ContDiff ℝ 2 F) : Differentiable ℝ F :=
  hF.differentiable (by norm_num)

lemma diff_pd {F : Eu ι → V} (hF : ContDiff ℝ 2 F) (i : ι) : Differentiable ℝ (pd i F) :=
  (hF.pd i).differentiable (by norm_num)

lemma lap_eq_laplacian {F : Eu ι → V} (hF : ContDiff ℝ 2 F) (S : Eu ι) :
    lap F S = Laplacian.laplacian F S := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F
    (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) S :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) S
  show fderiv ℝ (fun y => fderiv ℝ F y (e i)) S (e i) = _
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp [e]

section rules

variable {b : Eu ι → Eu ι} {s : ℝ}

lemma pd_add {F G : Eu ι → V} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : ι) :
    pd i (fun S => F S + G S) = fun S => pd i F S + pd i G S := by
  funext S; simp [pd, fderiv_fun_add (hF S) (hG S)]

lemma lap_add {F G : Eu ι → V} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (S : Eu ι) :
    lap (fun S => F S + G S) S = lap F S + lap G S := by
  simp only [lap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_add (diff_of hF) (diff_of hG), pd_add (diff_pd hF i) (diff_pd hG i)]

lemma gen_add {F G : Eu ι → V} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (S : Eu ι) :
    gen b s (fun S => F S + G S) S = gen b s F S + gen b s G S := by
  simp only [gen, lap_add hF hG, fderiv_fun_add (diff_of hF S) (diff_of hG S), smul_add,
    add_apply]
  abel

lemma pd_const_smul {F : Eu ι → V} (hF : Differentiable ℝ F) (c : ℝ) (i : ι) :
    pd i (fun S => c • F S) = fun S => c • pd i F S := by
  funext S; simp [pd, fderiv_fun_const_smul (hF S)]

lemma gen_const_smul {F : Eu ι → V} (hF : ContDiff ℝ 2 F) (c : ℝ) (S : Eu ι) :
    gen b s (fun S => c • F S) S = c • gen b s F S := by
  have : lap (fun S => c • F S) S = c • lap F S := by
    simp only [lap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_const_smul (diff_of hF), pd_const_smul (diff_pd hF i)]
  simp only [gen, this, fderiv_fun_const_smul (diff_of hF S), smul_add,
    smul_apply]
  rw [smul_comm]

lemma gen_const (c : V) (S : Eu ι) : gen b s (fun _ => c) S = 0 := by
  have : pd (V := V) (ι := ι) = fun i F S => fderiv ℝ F S (e i) := rfl
  simp [gen, lap, this]

lemma gen_sum {J : Type*} (T : Finset J) {F : J → Eu ι → V} (hF : ∀ j, ContDiff ℝ 2 (F j))
    (S : Eu ι) : gen b s (fun S => ∑ j ∈ T, F j S) S = ∑ j ∈ T, gen b s (F j) S := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using gen_const (b := b) (s := s) (0 : V) S
  | insert j T hj ih =>
    simp only [Finset.sum_insert hj]
    rw [gen_add (hF j) (ContDiff.sum fun j _ => hF j), ih]

/-- Product rule for the generator, with the cross term `s ∑ ∂ᵢF ∂ᵢG`. -/
lemma gen_mul {F G : Eu ι → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (S : Eu ι) :
    gen b s (fun S => F S * G S) S
      = F S * gen b s G S + G S * gen b s F S + s * ∑ i, pd i F S * pd i G S := by
  have h1 : ∀ i, pd i (fun S => F S * G S) = fun S => F S * pd i G S + G S * pd i F S := by
    intro i; funext S
    simp [pd, fderiv_fun_mul (diff_of hF S) (diff_of hG S)]
  have h2 : ∀ i, pd i (pd i (fun S => F S * G S)) S
      = F S * pd i (pd i G) S + G S * pd i (pd i F) S + 2 * (pd i F S * pd i G S) := by
    intro i
    rw [h1 i]
    have hd1 := diff_of hF S
    have hd2 := diff_of hG S
    have hd3 := diff_pd hF i S
    have hd4 := diff_pd hG i S
    show fderiv ℝ _ S (e i) = _
    rw [fderiv_fun_add (hd1.fun_mul hd4) (hd2.fun_mul hd3), fderiv_fun_mul hd1 hd4, fderiv_fun_mul hd2 hd3]
    simp only [add_apply, smul_apply, smul_eq_mul]
    simp only [pd]; ring
  simp only [gen, lap, h2, fderiv_fun_mul (diff_of hF S) (diff_of hG S), Finset.sum_add_distrib,
    ← Finset.mul_sum, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Chain rule for the generator with a `C²` function of one variable. -/
lemma gen_comp {F : Eu ι → ℝ} (hF : ContDiff ℝ 2 F) {g g1 g2 : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t) (S : Eu ι) :
    gen b s (fun S => g (F S)) S
      = g1 (F S) * gen b s F S + s / 2 * (g2 (F S) * ∑ i, pd i F S ^ 2) := by
  have hd := diff_of hF
  have h0 : ∀ S, fderiv ℝ (fun S => g (F S)) S = g1 (F S) • fderiv ℝ F S := fun S =>
    ((hg (F S)).comp_hasFDerivAt S (hd S).hasFDerivAt).fderiv
  have h1 : ∀ i, pd i (fun S => g (F S)) = fun S => g1 (F S) * pd i F S := by
    intro i; funext S; simp [pd, h0 S]
  have h2 : ∀ i, pd i (pd i (fun S => g (F S))) S
      = g1 (F S) * pd i (pd i F) S + g2 (F S) * pd i F S ^ 2 := by
    intro i
    rw [h1 i]
    have hc : HasFDerivAt (fun S => g1 (F S)) (g2 (F S) • fderiv ℝ F S) S :=
      (hg1 (F S)).comp_hasFDerivAt S (hd S).hasFDerivAt
    show fderiv ℝ _ S (e i) = _
    rw [fderiv_fun_mul hc.differentiableAt (diff_pd hF i S), hc.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    simp only [pd]; ring
  simp only [gen, lap, h2, h0 S, Finset.sum_add_distrib, ← Finset.mul_sum,
    smul_apply, smul_eq_mul]
  ring

end rules

section inner

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {b : Eu ι → Eu ι} {s : ℝ}

/-- `L‖w‖² = 2⟪w, Lw⟫ + s ∑ ‖∂ᵢw‖²`. -/
lemma gen_norm_sq {w : Eu ι → W} (hw : ContDiff ℝ 2 w) (S : Eu ι) :
    gen b s (fun S => ‖w S‖ ^ 2) S
      = 2 * inner ℝ (w S) (gen b s w S) + s * ∑ i, ‖pd i w S‖ ^ 2 := by
  have hd := diff_of hw
  have h0 : ∀ S v, fderiv ℝ (fun S => ‖w S‖ ^ 2) S v = 2 * inner ℝ (w S) (fderiv ℝ w S v) := by
    intro S v
    have := (hd S).hasFDerivAt.norm_sq
    rw [this.fderiv]; simp
  have h1 : ∀ i, pd i (fun S => ‖w S‖ ^ 2) = fun S => 2 * inner ℝ (w S) (pd i w S) := by
    intro i; funext S; exact h0 S _
  have h2 : ∀ i, pd i (pd i (fun S => ‖w S‖ ^ 2)) S
      = 2 * inner ℝ (w S) (pd i (pd i w) S) + 2 * ‖pd i w S‖ ^ 2 := by
    intro i
    rw [h1 i]
    show fderiv ℝ _ S (e i) = _
    have hd2 := diff_pd hw i S
    rw [fderiv_const_mul ((hd S).inner ℝ hd2)]
    simp only [smul_apply, smul_eq_mul]
    rw [fderiv_inner_apply ℝ (hd S) hd2, ← real_inner_self_eq_norm_sq]
    simp only [pd]; ring
  simp only [gen, lap, h2, h0 S, Finset.sum_add_distrib, ← Finset.mul_sum, inner_add_right,
    inner_smul_right, inner_sum, smul_eq_mul]
  ring

/-- `|∇‖w‖²|² ≤ 4 ‖w‖² ∑ ‖∂ᵢw‖²`. -/
lemma sum_pd_norm_sq_le {w : Eu ι → W} (hw : ContDiff ℝ 2 w) (S : Eu ι) :
    ∑ i, pd i (fun S => ‖w S‖ ^ 2) S ^ 2 ≤ 4 * ‖w S‖ ^ 2 * ∑ i, ‖pd i w S‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have : pd i (fun S => ‖w S‖ ^ 2) S = 2 * inner ℝ (w S) (pd i w S) := by
    show fderiv ℝ _ S (e i) = _
    rw [((diff_of hw) S).hasFDerivAt.norm_sq.fderiv]; simp [pd]
  rw [this]
  have h := abs_real_inner_le_norm (w S) (pd i w S)
  have h2 : inner ℝ (w S) (pd i w S) ^ 2 ≤ (‖w S‖ * ‖pd i w S‖) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (inner ℝ (w S) (pd i w S))]) ((le_abs_self _).trans h)
  nlinarith

end inner

end NoiseWindows
