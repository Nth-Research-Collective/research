import LeeYang.SingleSite
import LeeYang.Dobrushin
import LeeYang.Spread

/-! Corollary 1.5 (c): exponential decay in a non-zero uniform field. -/

open Finset Filter Topology MeasureTheory Function

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

local notation "ES" m => EuclideanSpace ℝ (Fin (m + 2))

/-- The uniform complex field `z e₁`. -/
def unifC (m : ℕ) (V : Type u) (z : ℂ) : V → Fin (m + 2) → ℂ := fun _ j => if j = 0 then z else 0

/-- `∂² log Z / ∂h_{x,i} ∂h_{y,j}`: the derivative of `⟨s_{x,i}⟩_h` with respect to `h_{y,j}`. -/
noncomputable def hess (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (x : V) (i : Fin (m + 2)) (y : V)
    (j : Fin (m + 2)) : ℂ :=
  deriv (fun t : ℂ => mvec J (fun v k => h v k + t * if v = y ∧ k = j then 1 else 0) x i) 0

/-- The graph of the couplings. -/
def cgraph (J : V → V → ℝ) : SimpleGraph V := SimpleGraph.fromRel fun x y => 0 < J x y

theorem exC_hasDeriv (J : V → V → ℝ) (h k : V → Fin (m + 2) → ℂ) {A : (V → Sph m) → ℂ} (hA : Continuous A)
    (z : ℂ) (hz : Zrot J (fun x j => h x j + z * k x j) ≠ 0) :
    HasDerivAt (fun z : ℂ => exC J (fun x j => h x j + z * k x j) A)
      (exC J (fun x j => h x j + z * k x j) (fun s => A s * ∑ x, dot (k x) (cvec (s x))) -
        exC J (fun x j => h x j + z * k x j) A *
          exC J (fun x j => h x j + z * k x j) fun s => ∑ x, dot (k x) (cvec (s x))) z := by
  have h1 := hasDerivAt_field J h k hA z
  have h2 := hasDerivAt_field J h k (A := fun _ => 1) continuous_const z
  simp only [one_mul] at h2
  refine (h1.div h2 hz).congr_deriv ?_
  unfold exC
  rw [← Zrot_def]
  field_simp

theorem dot_single (x y : V) (j : Fin (m + 2)) (s : V → Sph m) :
    ∑ v, dot (fun k => if v = y ∧ k = j then 1 else 0) (cvec (s v)) = cvec (s y) j := by
  rw [sum_eq_single y]
  · simp [dot]
  · intro v _ hv; simp [dot, hv]
  · simp

theorem hess_eq (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (hz : Zrot J h ≠ 0) (x : V) (i : Fin (m + 2))
    (y : V) (j : Fin (m + 2)) :
    hess J h x i y j = exC J h (fun s => cvec (s x) i * cvec (s y) j) -
      exC J h (fun s => cvec (s x) i) * exC J h fun s => cvec (s y) j := by
  have h1 := exC_hasDeriv J h (fun v k => if v = y ∧ k = j then 1 else 0) (continuous_cvec_apply x i) 0
    (by simpa using hz)
  simp only [zero_mul, add_zero, dot_single x y j] at h1
  exact h1.deriv

theorem unifC_Omega {z : ℂ} (hz : z ∈ RHP) (x : V) : unifC m V z x ∈ Omega m := by
  rw [mem_Omega_iff]
  have hz' : 0 < z.re := hz
  simp only [unifC, if_true, Fin.succ_ne_zero, if_false, Complex.zero_im]
  exact ⟨hz', by simp; positivity⟩

theorem hess_diff (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (x : V) (i : Fin (m + 2)) (y : V) (j : Fin (m + 2)) :
    DifferentiableOn ℂ (fun z => hess J (unifC m V z) x i y j) RHP := by
  have hne : ∀ z ∈ RHP, Zrot J (unifC m V z) ≠ 0 := fun z hz => main_ne_zero J hJ _ (unifC_Omega hz)
  have key : ∀ {A : (V → Sph m) → ℂ}, Continuous A → DifferentiableOn ℂ (fun z => exC J (unifC m V z) A) RHP := by
    intro A hA z hz
    have e : ∀ z : ℂ, (fun (x : V) (j : Fin (m + 2)) => (0 : ℂ) + z * unifC m V 1 x j) = unifC m V z := by
      intro z; funext x j; unfold unifC; split_ifs <;> simp
    have h1 := exC_hasDeriv J (fun _ _ => (0 : ℂ)) (unifC m V 1) hA z (by rw [e]; exact hne z hz)
    simp only [e] at h1
    exact h1.differentiableAt.differentiableWithinAt
  have h1 := (key ((continuous_cvec_apply x i).mul (continuous_cvec_apply y j))).sub
    ((key (continuous_cvec_apply x i)).mul (key (continuous_cvec_apply y j)))
  exact h1.congr fun z hz => hess_eq J _ (hne z hz) x i y j

/-! ### Step 1: a uniform bound -/

theorem gibbs_abs_le (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) {A : (V → Sph m) → ℝ} (hA : Continuous A)
    {B : ℝ} (hB : ∀ s, |A s| ≤ B) : |gibbs J h A| ≤ B := by
  have hE := Real.continuous_exp.comp (Er_cont J h)
  have hE' : Continuous fun s : V → Sph m => Real.exp (Er J h s) := hE
  unfold gibbs
  rw [abs_div, abs_of_pos (Zr_pos J h), div_le_iff₀ (Zr_pos J h), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (integrable_spins_real (by fun_prop))
    (integrable_spins_real (by fun_prop)) fun s => ?_)
  show |A s * Real.exp (Er J h s)| ≤ B * Real.exp (Er J h s)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hB s) (Real.exp_pos _).le

theorem co_abs (s : Sph m) (j : Fin (m + 2)) : |co s j| ≤ 1 := by
  have := sph_coord s j
  rwa [cvec_co, Complex.norm_real, Real.norm_eq_abs] at this

/-- A bound for the magnetization in fields that are close to a uniform field. -/
theorem mvec_bound {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) {z t : ℂ}
    (hz : ‖z - R‖ ≤ R - δ) (ht : ‖t‖ ≤ δ / 4) (x y : V) (i j : Fin (m + 2)) :
    ‖mvec J (fun v k => unifC m V z v k + t * if v = y ∧ k = j then 1 else 0) x i‖ ≤
      2 * ((2 + 2 * (2 + δ / (2 * R))) / (δ / (2 * R))) := by
  have hR : 0 < R := hδ.trans hδR
  set r := δ / (2 * R) with hr
  have hr0 : 0 < r := by positivity
  let k : V → Fin (m + 2) → ℂ := fun v k => (if k = 0 then z - R else 0) + t * if v = y ∧ k = j then 1 else 0
  have hf1 : (fun v l => unifC m V (R : ℂ) v l + (1 : ℂ) * k v l) =
      fun v l => unifC m V z v l + t * if v = y ∧ l = j then 1 else 0 := by
    funext v l; simp only [k, unifC]; split_ifs <;> ring
  -- the path stays in the tube
  have hOm : ∀ lam : ℂ, lam ∈ Metric.ball (0 : ℂ) (1 + r) → ∀ v, (fun l => unifC m V (R : ℂ) v l + lam * k v l) ∈ Omega m := by
    intro lam hlam v
    rw [mem_ball_zero_iff] at hlam
    have hl0 := norm_nonneg lam
    have ht0 := norm_nonneg t
    have hmain : ‖lam‖ * (‖z - R‖ + ‖t‖) + ‖lam‖ * ‖t‖ < R := by
      have h1 : ‖z - R‖ + ‖t‖ + ‖t‖ ≤ R - δ / 2 := by linarith
      have h2 : ‖lam‖ * (‖z - R‖ + ‖t‖ + ‖t‖) ≤ ‖lam‖ * (R - δ / 2) := mul_le_mul_of_nonneg_left h1 hl0
      have h3 : ‖lam‖ * (R - δ / 2) ≤ (1 + r) * (R - δ / 2) :=
        mul_le_mul_of_nonneg_right hlam.le (by linarith)
      have h4 : (1 + r) * (R - δ / 2) = R - r * (δ / 2) := by rw [hr]; field_simp; ring
      have h5 : 0 < r * (δ / 2) := by positivity
      nlinarith
    have hfirst : R - ‖lam‖ * (‖z - R‖ + ‖t‖) ≤ (unifC m V (R : ℂ) v 0 + lam * k v 0).re := by
      have h1 : ‖lam * k v 0‖ ≤ ‖lam‖ * (‖z - R‖ + ‖t‖) := by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (by simp) ?_)) hl0
        rw [norm_mul]; split_ifs <;> simp
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm (lam * k v 0)).trans h1)).1
      have h3 : (unifC m V (R : ℂ) v 0).re = R := by simp [unifC]
      rw [Complex.add_re, h3]; linarith
    have hperp : ∑ l : Fin (m + 1), (unifC m V (R : ℂ) v l.succ + lam * k v l.succ).im ^ 2 ≤ (‖lam‖ * ‖t‖) ^ 2 := by
      have h1 : ∀ l : Fin (m + 1), (unifC m V (R : ℂ) v l.succ + lam * k v l.succ).im ^ 2 ≤
          if l.succ = j then (‖lam‖ * ‖t‖) ^ 2 else 0 := by
        intro l
        by_cases hl : l.succ = j
        · rw [if_pos hl, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans ?_) 2
          have : unifC m V (R : ℂ) v l.succ + lam * k v l.succ = lam * (t * if v = y ∧ l.succ = j then 1 else 0) := by
            simp [unifC, k]
          rw [this, norm_mul, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ hl0
          split_ifs <;> simp
        · rw [if_neg hl]
          have : unifC m V (R : ℂ) v l.succ + lam * k v l.succ = 0 := by simp [unifC, k, hl]
          rw [this]; simp
      refine (sum_le_sum fun l _ => h1 l).trans ?_
      by_cases hj : ∃ l : Fin (m + 1), l.succ = j
      · obtain ⟨l₀, rfl⟩ := hj
        simp only [Fin.succ_inj, sum_ite_eq', mem_univ, if_true, le_refl]
      · push Not at hj
        simp only [if_neg (hj _), sum_const_zero]; positivity
    rw [mem_Omega_iff]
    have h6 : ‖lam‖ * ‖t‖ < (unifC m V (R : ℂ) v 0 + lam * k v 0).re := by linarith
    have h7 : 0 ≤ ‖lam‖ * ‖t‖ := by positivity
    exact ⟨h7.trans_lt h6, hperp.trans_lt (pow_lt_pow_left₀ h6 h7 two_ne_zero)⟩
  -- one linear functional
  have key : ∀ w : Fin (m + 1) → ℝ, ∑ l, w l ^ 2 ≤ 1 →
      ‖exC J (fun v l => unifC m V z v l + t * if v = y ∧ l = j then 1 else 0) fun s => gform w (cvec (s x))‖ ≤
        (2 + 2 * (2 + r)) / r := by
    intro w hw
    let F : ℂ → ℂ := fun lam => exC J (fun v l => unifC m V (R : ℂ) v l + lam * k v l) fun s => gform w (cvec (s x))
    have hF : DifferentiableOn ℂ (fun lam => -F lam) (Metric.ball 0 (1 + r)) := fun lam hlam =>
      (exC_hasDeriv J _ k (continuous_gform w x) lam
        (main_ne_zero J hJ _ (hOm lam hlam))).differentiableAt.neg.differentiableWithinAt
    have hmaps : Set.MapsTo (fun lam => -F lam) (Metric.ball 0 (1 + r)) {z | z.re ≤ 1} := by
      intro lam hlam
      have := re_gform_nonneg J hJ _ (hOm lam hlam) x w hw
      show (-F lam).re ≤ 1
      rw [Complex.neg_re]
      have h1 : 0 ≤ (F lam).re := this
      linarith
    have h1 := Complex.borelCaratheodory one_pos hF hmaps (by linarith) (z := 1) (by
      rw [mem_ball_zero_iff, norm_one]; linarith)
    have hF0 : ‖F 0‖ ≤ 2 := by
      have e1 : F 0 = exC J (fun v l => ((unif m V R v l : ℝ) : ℂ)) fun s => gform w (cvec (s x)) := by
        simp only [F, zero_mul, add_zero]
        congr 1; funext v l; unfold unifC unif; split_ifs <;> simp
      have hsplit := exC_lin J (fun v l => ((unif m V R v l : ℝ) : ℂ)) (univ : Finset (Fin 2)) ![1, Complex.I]
        (A := ![fun s : V → Sph m => ((co (s x) 0 : ℝ) : ℂ), fun s => ((perp w x s : ℝ) : ℂ)]) (by
          intro i; fin_cases i
          · exact Complex.continuous_ofReal.comp (continuous_co x 0)
          · exact Complex.continuous_ofReal.comp (continuous_perp w x))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, exC_real] at hsplit
      have e2 : (fun s : V → Sph m => gform w (cvec (s x))) =
          fun s => (co (s x) 0 : ℂ) + Complex.I * (perp w x s : ℂ) := funext fun s => gform_real w x s
      rw [e1, e2, hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have b1 := gibbs_abs_le J (unif m V R) (continuous_co x 0) fun s => co_abs (s x) 0
      have b2 := gibbs_abs_le J (unif m V R) (continuous_perp w x) (B := 1) fun s => by
        have h2 := sum_mul_sq_le_sq_mul_sq univ (fun l : Fin (m + 1) => w l) fun l => co (s x) l.succ
        have h3 := co_sq (s x)
        rw [Fin.sum_univ_succ] at h3
        have h4 : ∑ l : Fin (m + 1), co (s x) l.succ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (co (s x) 0)]
        have h5 : perp w x s ^ 2 ≤ 1 := by
          refine h2.trans (mul_le_one₀ hw (sum_nonneg fun _ _ => sq_nonneg _) h4)
        exact abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two]; exact h5)
      linarith
    have e3 : F 1 = exC J (fun v l => unifC m V z v l + t * if v = y ∧ l = j then 1 else 0)
        fun s => gform w (cvec (s x)) := by simp only [F, hf1]
    rw [norm_neg, e3, norm_neg, norm_one, show 1 + r - 1 = r by ring] at h1
    refine h1.trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hr0.le
    nlinarith [norm_nonneg (F 0)]
  set H : V → Fin (m + 2) → ℂ := fun v l => unifC m V z v l + t * if v = y ∧ l = j then 1 else 0 with hH
  have hB0 : 0 ≤ (2 + 2 * (2 + r)) / r := by positivity
  have k0 := key 0 (by simp)
  have e0 : (fun s : V → Sph m => gform 0 (cvec (s x))) = fun s => cvec (s x) 0 := by
    funext s; simp [gform]
  rw [e0] at k0
  refine Fin.cases ?_ (fun l => ?_) i
  · show ‖exC J H fun s => cvec (s x) 0‖ ≤ _
    linarith
  · have k1 := key (fun l' => if l' = l then 1 else 0) (by simp)
    have e1 : (fun s : V → Sph m => cvec (s x) l.succ) = fun s => ∑ q : Fin 2, ![-Complex.I, Complex.I] q *
        ![fun s : V → Sph m => gform (fun l' => if l' = l then 1 else 0) (cvec (s x)), fun s => cvec (s x) 0] q s := by
      funext s
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, gform]
      have : ∑ i : Fin (m + 1), Complex.I * ((if i = l then (1 : ℝ) else 0 : ℝ) : ℂ) * cvec (s x) i.succ =
          Complex.I * cvec (s x) l.succ := by
        rw [sum_eq_single l]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [this]; linear_combination (cvec (s x) l.succ) * Complex.I_sq
    show ‖exC J H fun s => cvec (s x) l.succ‖ ≤ _
    rw [e1, exC_lin]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul]
      linarith
    · intro q; fin_cases q
      · exact continuous_gform _ x
      · exact continuous_cvec_apply x 0

theorem hess_bound {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ RHP) : ∃ M : ℝ, 0 < M ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ), (∀ x y, 0 ≤ J x y) →
      ∀ z ∈ C, ∀ (x y : V) (i j : Fin (m + 2)), ‖hess J (unifC m V z) x i y j‖ ≤ M := by
  obtain ⟨R, δ, hδ, hδR, _, hRC⟩ := big_disc hC hCU
  have hR : 0 < R := hδ.trans hδR
  set B := 2 * ((2 + 2 * (2 + δ / (2 * R))) / (δ / (2 * R))) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B / (δ / 4), by positivity, fun V _ _ J hJ z hz x y i j => ?_⟩
  have hOm : ∀ t : ℂ, ‖t‖ ≤ δ / 4 → ∀ v, (fun l => unifC m V z v l + t * if v = y ∧ l = j then 1 else 0) ∈ Omega m := by
    intro t ht v
    have hzre : δ ≤ z.re := by
      have h1 := (abs_le.1 ((Complex.abs_re_le_norm (z - R)).trans (hRC z hz))).1
      simp at h1; linarith
    rw [mem_Omega_iff]
    have h0 : 3 * (δ / 4) ≤ (unifC m V z v 0 + t * if v = y ∧ 0 = j then 1 else 0).re := by
      have h1 : ‖t * if v = y ∧ (0 : Fin (m + 2)) = j then 1 else 0‖ ≤ δ / 4 := by
        rw [norm_mul]; split_ifs <;> simp <;> linarith
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
      rw [Complex.add_re]
      have h3 : (unifC m V z v 0).re = z.re := by simp [unifC]
      rw [h3]; linarith
    have h1 : ∀ l : Fin (m + 1), (unifC m V z v l.succ + t * if v = y ∧ l.succ = j then 1 else 0).im ^ 2 ≤
        if l.succ = j then (δ / 4) ^ 2 else 0 := by
      intro l
      by_cases hl : l.succ = j
      · rw [if_pos hl, ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans ?_) 2
        have : unifC m V z v l.succ = 0 := by simp [unifC]
        rw [this, zero_add, norm_mul]; split_ifs <;> simp <;> linarith
      · rw [if_neg hl]; simp [unifC, hl]
    have h2 : ∑ l : Fin (m + 1), (if l.succ = j then (δ / 4) ^ 2 else 0) ≤ (δ / 4) ^ 2 := by
      by_cases hj : ∃ l : Fin (m + 1), l.succ = j
      · obtain ⟨l₀, rfl⟩ := hj
        simp only [Fin.succ_inj, sum_ite_eq', mem_univ, if_true, le_refl]
      · push Not at hj
        simp only [if_neg (hj _), sum_const_zero]; positivity
    have h3 : δ / 4 < (unifC m V z v 0 + t * if v = y ∧ 0 = j then 1 else 0).re := by linarith
    exact ⟨by linarith, ((sum_le_sum fun l _ => h1 l).trans h2).trans_lt
      (pow_lt_pow_left₀ h3 (by positivity) two_ne_zero)⟩
  unfold hess
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun t ht => ?_
  · refine DifferentiableOn.diffContOnCl fun t ht => ?_
    have ht' : ‖t‖ ≤ δ / 4 := by
      have := Metric.closure_ball_subset_closedBall ht
      simpa using this
    exact (exC_hasDeriv J (unifC m V z) (fun v l => if v = y ∧ l = j then 1 else 0) (continuous_cvec_apply x i) t
      (main_ne_zero J hJ _ (hOm t ht'))).differentiableAt.differentiableWithinAt
  · exact mvec_bound hδ hδR J hJ (hRC z hz) (by simpa using (mem_sphere_iff_norm.1 ht).le) x y i j

/-! ### Step 2: strong real fields -/

/-- The field at `v` produced by `H e₁` and the other spins. -/
noncomputable def lfield (J : V → V → ℝ) (H : ℝ) (v : V) (s : V → Sph m) : ES m :=
  (WithLp.toLp 2 fun j => if j = 0 then H else 0) + ∑ w ∈ univ.erase v, J v w • (s w : ES m)

theorem Er_update (J : V → V → ℝ) (hJs : ∀ x y, J x y = J y x) (H : ℝ) (v : V) (s : V → Sph m) :
    ∃ c : ℝ, ∀ t, Er J (unif m V H) (update s v t) = c + hdot (lfield J H v s) t := by
  let q : V → V → ℝ := fun x y => if x = y then 0 else J x y * ∑ j, co (s x) j * co (s y) j
  refine ⟨1 / 2 * ∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, q x y +
    ∑ x ∈ univ.erase v, ∑ j, unif m V H x j * co (s x) j, fun t => ?_⟩
  set S := update s v t with hS
  have hSv : S v = t := update_self _ _ _
  have hSw : ∀ w ∈ univ.erase v, S w = s w := fun w hw => update_of_ne (ne_of_mem_erase hw) _ _
  let b : V → ℝ := fun w => J v w * ∑ j, co t j * co (s w) j
  have h1 : ∀ x ∈ univ.erase v, ∑ y, (if x = y then 0 else J x y * ∑ j, co (S x) j * co (S y) j) =
      b x + ∑ y ∈ univ.erase v, q x y := by
    intro x hx
    rw [← add_sum_erase univ _ (mem_univ v), if_neg (ne_of_mem_erase hx), hSv, hSw x hx]
    congr 1
    · simp only [b]; rw [hJs x v]; congr 1; exact sum_congr rfl fun j _ => mul_comm _ _
    · exact sum_congr rfl fun y hy => by rw [hSw y hy]
  have h2 : ∑ y, (if v = y then 0 else J v y * ∑ j, co (S v) j * co (S y) j) = ∑ y ∈ univ.erase v, b y := by
    rw [← add_sum_erase univ _ (mem_univ v), if_pos rfl, zero_add]
    exact sum_congr rfl fun y hy => by rw [if_neg (ne_of_mem_erase hy).symm, hSv, hSw y hy]
  have h3 : hdot (lfield J H v s) t = (∑ j, unif m V H v j * co t j) + ∑ w ∈ univ.erase v, b w := by
    unfold hdot lfield
    simp only [PiLp.add_apply, add_mul, sum_add_distrib]
    congr 1
    simp only [b, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have : (∑ w ∈ univ.erase v, J v w • (s w : ES m)) j = ∑ w ∈ univ.erase v, J v w * co (s w) j := by
      simp [co]
    rw [this, sum_mul]
    exact sum_congr rfl fun w _ => by ring
  unfold Er
  rw [← add_sum_erase univ (fun x => ∑ y, (if x = y then 0 else J x y * ∑ j, co (S x) j * co (S y) j)) (mem_univ v),
    ← add_sum_erase univ (fun x => ∑ j, unif m V H x j * co (S x) j) (mem_univ v), h2, sum_congr rfl h1,
    sum_add_distrib, h3, hSv]
  have h4 : ∑ x ∈ univ.erase v, ∑ j, unif m V H x j * co (S x) j =
      ∑ x ∈ univ.erase v, ∑ j, unif m V H x j * co (s x) j := sum_congr rfl fun x hx => by rw [hSw x hx]
  rw [h4]; ring

/-- The Boltzmann weight. -/
noncomputable def bw (J : V → V → ℝ) (H : ℝ) : Wt m V :=
  ⟨fun s => Real.exp (Er J (unif m V H) s), Real.continuous_exp.comp (Er_cont J _), fun _ => Real.exp_pos _⟩

theorem cond_eq (J : V → V → ℝ) (hJs : ∀ x y, J x y = J y x) (H : ℝ) (v : V) (s : V → Sph m) (g : Sph m → ℝ) :
    (∫ t, g t * (bw (m := m) J H).w (update s v t) ∂(sigma m)) / (∫ t, (bw J H).w (update s v t) ∂(sigma m)) =
      gib (lfield J H v s) g := by
  obtain ⟨c, hc⟩ := Er_update J hJs H v s
  have h1 : ∀ t, (bw (m := m) J H).w (update s v t) = Real.exp c * Real.exp (hdot (lfield J H v s) t) := by
    intro t; show Real.exp _ = _; rw [hc, Real.exp_add]
  have h2 : ∀ t, g t * (Real.exp c * Real.exp (hdot (lfield J H v s) t)) =
      Real.exp c * (g t * Real.exp (hdot (lfield J H v s) t)) := fun t => by ring
  simp only [h1, h2]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos c).ne', gib]

theorem lfield_near (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) {K : ℝ}
    (hK : ∀ x, ∑ y ∈ univ.erase x, J x y ≤ K) (H : ℝ) (v : V) (s : V → Sph m) :
    ‖lfield J H v s - WithLp.toLp 2 fun j => if j = 0 then H else 0‖ ≤ K := by
  unfold lfield
  rw [add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ => ?_).trans (hK v))
  rw [norm_smul, Real.norm_of_nonneg (hJ v w)]
  have : ‖(s w : ES m)‖ = 1 := by simp
  rw [this, mul_one]

theorem norm_e (H : ℝ) (hH : 0 ≤ H) : ‖(WithLp.toLp 2 fun j => if j = 0 then H else 0 : ES m)‖ = H := by
  have h1 : ‖(WithLp.toLp 2 fun j => if j = 0 then H else 0 : ES m)‖ ^ 2 = H ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [ite_pow]
  exact (pow_left_inj₀ (norm_nonneg _) hH two_ne_zero).1 h1

theorem dob (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (hJs : ∀ x y, J x y = J y x) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, ∑ y ∈ univ.erase x, J x y ≤ K) {H : ℝ} (hH : K < H) :
    (bw (m := m) J H).Dob fun v w => if v = w then 0 else 2 * J v w * Real.sqrt (2 * (m + 1) / (H - K)) := by
  intro v w hvw s b g d hg hd
  rw [cond_eq J hJs, cond_eq J hJs]; beta_reduce; rw [if_neg hvw]
  set e : ES m := WithLp.toLp 2 fun j => if j = 0 then H else 0 with he
  have hρ : 0 < H - K := by linarith
  have h1 := gib_field (lfield J H v s) (lfield J H v (update s w b)) hρ (fun τ hτ => by
    have a1 := lfield_near J hJ hK H v s
    have a2 := lfield_near J hJ hK H v (update s w b)
    have a3 : ‖(lfield J H v s + τ • (lfield J H v (update s w b) - lfield J H v s)) - e‖ ≤ K := by
      have : (lfield J H v s + τ • (lfield J H v (update s w b) - lfield J H v s)) - e =
          (1 - τ) • (lfield J H v s - e) + τ • (lfield J H v (update s w b) - e) := by module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1]
      have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1 - τ by linarith [hτ.2])
      have := mul_le_mul_of_nonneg_left a2 hτ.1
      linarith
    have a4 := norm_e (m := m) H (by linarith)
    have a5 := norm_sub_norm_le e (lfield J H v s + τ • (lfield J H v (update s w b) - lfield J H v s))
    rw [norm_sub_rev] at a5
    linarith) hg hd
  have h2 : ‖lfield J H v (update s w b) - lfield J H v s‖ ≤ 2 * J v w := by
    have : lfield J H v (update s w b) - lfield J H v s = J v w • ((b : ES m) - (s w : ES m)) := by
      unfold lfield
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single w]
      · rw [update_self, smul_sub]
      · intro x _ hx; rw [update_of_ne hx, sub_self]
      · intro hw; exact absurd (mem_erase.2 ⟨hvw.symm, mem_univ w⟩) hw
    rw [this, norm_smul, Real.norm_of_nonneg (hJ v w), mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (hJ v w)
    have b1 : ‖(b : ES m)‖ = 1 := by simp
    have b2 : ‖(s w : ES m)‖ = 1 := by simp
    rw [b1, b2]; norm_num
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd b b)
  refine h1.trans ?_
  rw [mul_comm d]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) hd0

theorem strong_field (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (hJs : ∀ x y, J x y = J y x) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, ∑ y ∈ univ.erase x, J x y ≤ K) {H : ℝ} (hH : K + 32 * (m + 1) * K ^ 2 + 1 ≤ H)
    (x y : V) (i j : Fin (m + 2)) {n : ℕ} (hn : (n : ℕ∞) ≤ (cgraph J).edist x y) :
    ‖hess J (unifC m V (H : ℂ)) x i y j‖ ≤ 2 * (1 / 2) ^ n := by
  have hKH : K < H := by nlinarith [sq_nonneg K, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set c : V → V → ℝ := fun v w => if v = w then 0 else 2 * J v w * Real.sqrt (2 * (m + 1) / (H - K)) with hc
  have hdob := dob (m := m) J hJ hJs hK0 hK hKH
  have hc0 : ∀ v w, 0 ≤ c v w := by
    intro v w; simp only [hc]; split_ifs
    · exact le_rfl
    · have := hJ v w; positivity
  have hsum : ∀ v, ∑ w, c v w ≤ 1 / 2 := by
    intro v
    have h1 : ∑ w, c v w = 2 * Real.sqrt (2 * (m + 1) / (H - K)) * ∑ w ∈ univ.erase v, J v w := by
      rw [← add_sum_erase univ _ (mem_univ v)]
      simp only [hc, if_true, zero_add, mul_sum]
      exact sum_congr rfl fun w hw => by rw [if_neg (ne_of_mem_erase hw).symm]; ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (hK v) (by positivity)).trans ?_
    have h2 : (2 * Real.sqrt (2 * (m + 1) / (H - K)) * K) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) (by linarith))]
      have : 0 < H - K := by linarith
      rw [show (2 : ℝ) ^ 2 * (2 * (m + 1) / (H - K)) * K ^ 2 = 8 * (m + 1) * K ^ 2 / (H - K) by ring, div_le_iff₀ this]
      linarith
    exact (abs_le_of_sq_le_sq' h2 (by norm_num)).2
  let l : V → ℕ := fun v => (min (n : ℕ∞) ((cgraph J).edist v y)).toNat
  have hlt : ∀ v, min (n : ℕ∞) ((cgraph J).edist v y) ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _)
  have hlc : ∀ v, ((l v : ℕ) : ℕ∞) = min (n : ℕ∞) ((cgraph J).edist v y) := fun v => ENat.coe_toNat (hlt v)
  have hly : l y = 0 := by simp [l]
  have hl : ∀ v w, c v w ≠ 0 → l v ≤ l w + 1 := by
    intro v w hvw
    have hne : v ≠ w := fun h => hvw (by simp [hc, h])
    have hJpos : 0 < J v w := lt_of_le_of_ne (hJ v w) fun h => hvw (by simp [hc, ← h])
    have hadj : (cgraph J).Adj v w := by
      rw [cgraph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl hJpos⟩
    have h1 : (cgraph J).edist v y ≤ 1 + (cgraph J).edist w y := by
      refine (SimpleGraph.edist_triangle (v := w)).trans (add_le_add ?_ le_rfl)
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]
    have h2 : ((l v : ℕ) : ℕ∞) ≤ ((l w + 1 : ℕ) : ℕ∞) := by
      rw [hlc]; push_cast; rw [hlc]
      rcases le_total (n : ℕ∞) ((cgraph J).edist w y) with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans le_self_add
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by rw [add_comm]; exact h1)
    exact_mod_cast h2
  have hlx : l x = n := by simp only [l]; rw [min_eq_left hn]; simp
  have hest := (bw (m := m) J H).decay hdob hc0 (by norm_num) (by norm_num) hsum y l hly hl
  have hosc : Osc (fun s : V → Sph m => co (s x) i) fun v => if v = x then 2 else 0 := by
    intro v s t
    show |co (update s v t x) i - co (s x) i| ≤ if v = x then 2 else 0
    split_ifs with hv
    · subst hv; rw [update_self]
      have h1 := abs_le.1 (co_abs t i); have h2 := abs_le.1 (co_abs (s v) i)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [update_of_ne (Ne.symm hv)]; simp
  have hB : ∀ a a', |(bw (m := m) J H).E y a (fun s => co (s x) i) - (bw J H).E y a' (fun s => co (s x) i)| ≤
      2 * (1 / 2) ^ n := by
    intro a a'
    refine (hest.2 _ _ (continuous_co x i) hosc a a').trans (le_of_eq ?_)
    rw [sum_eq_single x]
    · beta_reduce; rw [if_pos rfl, hlx]; ring
    · intro v _ hv; rw [if_neg hv, mul_zero]
    · simp
  have hcov := (bw (m := m) J H).cov_le y (continuous_co x i) (G := fun t => co t j) (by fun_prop)
    (fun t => co_abs t j) hB
  -- identify the second derivative with the covariance
  have hu : unifC m V (H : ℂ) = fun v l => ((unif m V H v l : ℝ) : ℂ) := by
    funext v l; unfold unifC unif; split_ifs <;> simp
  rw [hu, hess_eq J _ (Zrot_real_ne J _)]
  have e1 : (fun s : V → Sph m => cvec (s x) i * cvec (s y) j) =
      fun s => ((co (s x) i * co (s y) j : ℝ) : ℂ) := funext fun s => by
    rw [cvec_co, cvec_co]; push_cast; rfl
  rw [e1]
  simp only [cvec_co]
  rw [exC_real, exC_real, exC_real]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hcov

/-- **Corollary 1.5(c)**: exponential decay of the second derivatives of `log Z` in the uniform field
`z e₁`, uniformly in the volume and for `z` in a compact subset of the right half-plane. -/
theorem mass_gap (m : ℕ) (K : ℝ) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ {z | 0 < z.re}) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
      (∀ x y, 0 ≤ J x y) → (∀ x y, J x y = J y x) → (∀ x, ∑ y ∈ univ.erase x, J x y ≤ K) →
      ∀ z ∈ C, ∀ (x y : V) (i j : Fin (m + 2)) (n : ℕ), (n : ℕ∞) ≤ (cgraph J).edist x y →
        ‖hess J (unifC m V z) x i y j‖ ≤ A * Real.exp (-μ * n) := by
  set K' := max K 0 with hK'
  have hK0 : 0 ≤ K' := le_max_right _ _
  obtain ⟨X, hX, C', hC', hCU', θ, hθ, hsp⟩ := spread hC hCU
    (show (0 : ℝ) < K' + 32 * (m + 1) * K' ^ 2 + 1 by positivity)
  obtain ⟨M₀, hM₀, hbd⟩ := hess_bound.{u} (m := m) hC' hCU'
  set M := max M₀ 2 with hM
  have hM2 : 2 ≤ M := le_max_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨M, θ * Real.log 2, by linarith, by positivity, fun V _ _ J hJ hJs hK z hz x y i j n hn => ?_⟩
  have hKx : ∀ x, ∑ y ∈ univ.erase x, J x y ≤ K' := fun x => (hK x).trans (le_max_left _ _)
  have h1 := hsp (fun z => hess J (unifC m V z) x i y j) (hess_diff J hJ x i y j) M ((1 / 2) ^ n) (by linarith)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    (fun z hz => (hbd V J hJ z hz x y i j).trans (le_max_left _ _))
    (fun h hh _ => by
      refine (strong_field J hJ hJs hK0 hKx hh x y i j hn).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hM2 (by positivity)) z hz
  refine h1.trans (le_of_eq ?_)
  rw [mul_comm M]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  congr 1
  rw [one_div, Real.log_inv]; ring

end LeeYang
