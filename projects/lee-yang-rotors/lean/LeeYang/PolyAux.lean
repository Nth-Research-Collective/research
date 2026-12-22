import LeeYang.MultiGrace
import LeeYang.TubeLemmas
import LeeYang.Param

/-! Factors of the Boltzmann weight, dilations, and positivity at zero field. -/

open MvPolynomial Finset Filter Topology MeasureTheory

set_option linter.unusedSimpArgs false

namespace LeeYang

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

/-- The complex coordinates of a point of the real sphere. -/
noncomputable def cvec (s : Sph m) : Fin (m + 2) → ℂ :=
  fun j => ((s : EuclideanSpace ℝ (Fin (m + 2))) j : ℂ)

/-- The linear form `(1, iv)·s`. -/
noncomputable def gform (v : Fin (m + 1) → ℝ) (s : Fin (m + 2) → ℂ) : ℂ :=
  s 0 + ∑ i : Fin (m + 1), Complex.I * v i * s i.succ

/-- The bilinear form `s·diag(1, R)s'`. -/
noncomputable def bform (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s s' : Fin (m + 2) → ℂ) : ℂ :=
  ∑ j, s j * actT R s' j

/-- Homogeneous form of a pair factor. -/
noncomputable def hpair (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) (y y' : Pt m) : ℂ :=
  y none * y' none + ε * bform R (fun j => y (some j)) (fun j => y' (some j))

/-- Homogeneous form of a field factor. -/
noncomputable def hfield (v : Fin (m + 1) → ℝ) (ζ : ℂ) (y : Pt m) : ℂ :=
  y none + ζ * gform v fun j => y (some j)

theorem X_rep (x : V) (o : Option (Fin (m + 2))) :
    Rep (Pi.single x 1) fun y : V → Pt m => y x o :=
  (rep_single x (isHomogeneous_X ℂ o)).congr rfl fun y => by simp

theorem gform_rep (x : V) (v : Fin (m + 1) → ℝ) :
    Rep (Pi.single x 1) fun y : V → Pt m => gform v fun j => y x (some j) :=
  (X_rep x _).add (rep_sum (univ : Finset (Fin (m + 1))) (fun _ _ => (X_rep x _).smul _) univ_nonempty)

theorem hfield_rep (x : V) (v : Fin (m + 1) → ℝ) (ζ : ℂ) :
    Rep (Pi.single x 1) fun y : V → Pt m => hfield v ζ (y x) :=
  (X_rep x _).add ((gform_rep x v).smul ζ)

theorem actT_rep (x : V) (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 2)) :
    Rep (Pi.single x 1) fun y : V → Pt m => actT R (fun j => y x (some j)) j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact X_rep x (some 0)
  · exact rep_sum (univ : Finset (Fin (m + 1))) (fun _ _ => (X_rep x _).smul _) univ_nonempty

theorem hpair_rep (x x' : V) (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) :
    Rep (Pi.single x 1 + Pi.single x' 1) fun y : V → Pt m => hpair R ε (y x) (y x') :=
  ((X_rep x _).mul (X_rep x' _)).add
    ((rep_sum (univ : Finset (Fin (m + 2))) (fun j _ => (X_rep x (some j)).mul (actT_rep x' R j)) univ_nonempty).smul _)

/-! ### The factors do not vanish on the Lie ball -/

theorem Xq_eq {q : Fin (m + 1) → ℂ} (h : Xq q none ≠ 0) (j : Fin (m + 2)) :
    Xq q (some j) = Xq q none * sq q j := by rw [sq]; field_simp

theorem actT_smul (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (c : ℂ) (s : Fin (m + 2) → ℂ)
    (j : Fin (m + 2)) : actT R (fun j => c * s j) j = c * actT R s j := by
  refine Fin.cases rfl (fun i => ?_) j
  rw [actT_succ, actT_succ, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem hpair_ne {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : R.transpose * R = 1) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {q q' : Fin (m + 1) → ℂ} (hq : Ball q) (hq' : Ball q') :
    hpair R ε (Xq q) (Xq q') ≠ 0 := by
  have a := ball_X0 hq
  have b := ball_X0 hq'
  have h := factor_pair hR (sq_mem_Omega hq) (sq_mem_Omega hq') (sq_sum a) (sq_sum b) h0 h1
  have e : hpair R ε (Xq q) (Xq q') = Xq q none * Xq q' none *
      (1 + (ε : ℂ) * ∑ j, sq q j * actT R (sq q') j) := by
    simp only [hpair, bform, Xq_eq a, Xq_eq b, actT_smul]
    rw [show ∑ j, Xq q none * sq q j * (Xq q' none * actT R (sq q') j) =
      Xq q none * Xq q' none * ∑ j, sq q j * actT R (sq q') j by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    ring
  rw [e]; exact mul_ne_zero (mul_ne_zero a b) h

theorem hfield_ne {v : Fin (m + 1) → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) {ζ : ℂ} (hζ : 0 < ζ.re)
    {q : Fin (m + 1) → ℂ} (hq : Ball q) : hfield v ζ (Xq q) ≠ 0 := by
  have a := ball_X0 hq
  have h := factor_field (Omega_pair (sq_mem_Omega hq) v hv) hζ
  have e : hfield v ζ (Xq q) = Xq q none *
      (1 + ζ * (sq q 0 + ∑ i : Fin (m + 1), Complex.I * v i * sq q i.succ)) := by
    simp only [hfield, gform, Xq_eq a]
    rw [show ∑ i : Fin (m + 1), Complex.I * v i * (Xq q none * sq q i.succ) =
      Xq q none * ∑ i : Fin (m + 1), Complex.I * v i * sq q i.succ by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    ring
  rw [e]; exact mul_ne_zero a h

/-! ### The dilation -/

/-- The linear map that corresponds to `q ↦ c q`. -/
noncomputable def TP (m : ℕ) (c : ℝ) : Option (Fin (m + 2)) → PolyS m := fun o =>
  o.elim (C ((1 + c ^ 2) / 2 : ℂ) * X none + C ((1 - c ^ 2) / 2 : ℂ) * X (some 0))
    (Fin.cons (C ((1 - c ^ 2) / 2 : ℂ) * X none + C ((1 + c ^ 2) / 2 : ℂ) * X (some 0))
      fun i => C (c : ℂ) * X (some i.succ))

noncomputable def Tc (c : ℝ) (y : Pt m) : Pt m := fun o => eval y (TP m c o)

theorem TP_homog (c : ℝ) (o : Option (Fin (m + 2))) : (TP m c o).IsHomogeneous 1 := by
  have h : ∀ (a : ℂ) (o : Option (Fin (m + 2))), (C a * X o : PolyS m).IsHomogeneous 1 := by
    intro a o; simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X ℂ o)
  cases o with
  | none => exact (h _ _).add (h _ _)
  | some j => refine Fin.cases ((h _ _).add (h _ _)) (fun i => h _ _) j

theorem Tc_none (c : ℝ) (y : Pt m) : Tc c y none =
    (1 + c ^ 2) / 2 * y none + (1 - c ^ 2) / 2 * y (some 0) := by simp [Tc, TP]
theorem Tc_zero (c : ℝ) (y : Pt m) : Tc c y (some 0) =
    (1 - c ^ 2) / 2 * y none + (1 + c ^ 2) / 2 * y (some 0) := by simp [Tc, TP]
theorem Tc_succ (c : ℝ) (y : Pt m) (i : Fin (m + 1)) : Tc c y (some i.succ) = c * y (some i.succ) := by
  simp [Tc, TP]

theorem Tc_Xq (c : ℝ) (q : Fin (m + 1) → ℂ) : Tc c (Xq q) = Xq fun i => (c : ℂ) * q i := by
  have h : ∑ i, ((c : ℂ) * q i) ^ 2 = c ^ 2 * ∑ i, q i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  funext o
  cases o with
  | none => rw [Tc_none, Xq_none, Xq_zero, Xq_none, h]; ring
  | some j =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Tc_zero, Xq_none, Xq_zero, Xq_zero, h]; ring
    · rw [Tc_succ, Xq_succ, Xq_succ]; ring

theorem Tc_one (y : Pt m) : Tc 1 y = y := by
  funext o
  cases o with
  | none => rw [Tc_none]; push_cast; ring
  | some j =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Tc_zero]; push_cast; ring
    · rw [Tc_succ]; push_cast; ring

theorem continuous_Tc : Continuous fun p : ℝ × Pt m => Tc p.1 p.2 := by
  refine continuous_pi fun o => ?_
  cases o with
  | none => simp only [Tc_none]; fun_prop
  | some j =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Tc_zero]; fun_prop
    · simp only [Tc_succ]; fun_prop

theorem CBall.shrink {q : Fin (m + 1) → ℂ} (hq : CBall q) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Ball fun i => (r : ℂ) * q i := by
  have h : ∑ i, ((r : ℂ) * q i) ^ 2 = r ^ 2 * ∑ i, q i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h' : ∑ i, ‖(r : ℂ) * q i‖ ^ 2 = r ^ 2 * ∑ i, ‖q i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨a, b⟩ := hq
  set B := ‖∑ i, q i ^ 2‖
  have hB : 0 ≤ B := norm_nonneg _
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  have hr0 : 0 < r ^ 2 := by positivity
  have e : ‖∑ i, ((r : ℂ) * q i) ^ 2‖ = r ^ 2 * B := by
    rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlt : r ^ 2 * B < 1 := by nlinarith
  refine ⟨by rw [e]; exact hlt, ?_⟩
  rw [e, h']
  have hB2 : B ^ 2 ≤ 1 := pow_le_one₀ hB a
  nlinarith [mul_le_mul_of_nonneg_left b hr0.le,
    mul_pos (sub_pos.2 hr2) (show 0 < 1 - r ^ 2 * B ^ 2 by nlinarith)]

/-! ### Positivity at zero field -/

instance sigma_openPos (m : ℕ) : (sigma m).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  rw [sigma, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (hU.measure_ne_zero _ hne)

/-- The point `e₁` of the sphere. -/
noncomputable def e1S (m : ℕ) : Sph m :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem cvec_e1 (j : Fin (m + 2)) : cvec (e1S m) j = if j = 0 then 1 else 0 := by
  show (((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 2))) j : ℝ) : ℂ) = _
  rw [PiLp.single_apply]; split_ifs <;> simp

theorem continuous_cvec : Continuous (cvec : Sph m → _) := by
  refine continuous_pi fun i => ?_
  show Continuous fun s : Sph m => (((s : EuclideanSpace ℝ (Fin (m + 2))) i : ℝ) : ℂ)
  fun_prop

theorem continuous_cvec_apply (x : V) (j : Fin (m + 2)) :
    Continuous fun s : V → Sph m => cvec (s x) j := by
  show Continuous fun s : V → Sph m => (((s x : EuclideanSpace ℝ (Fin (m + 2))) j : ℝ) : ℂ)
  fun_prop

theorem continuous_bform (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : V) :
    Continuous fun s : V → Sph m => bform R (cvec (s x)) (cvec (s y)) := by
  have h : ∀ j, Continuous fun s : V → Sph m => actT R (cvec (s y)) j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [actT_zero]; exact continuous_cvec_apply y 0
    · simp only [actT_succ]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_cvec_apply y _)
  unfold bform
  exact continuous_finsetSum _ fun j _ => (continuous_cvec_apply x j).mul (h j)

theorem continuous_gform (v : Fin (m + 1) → ℝ) (x : V) :
    Continuous fun s : V → Sph m => gform v (cvec (s x)) := by
  unfold gform
  exact (continuous_cvec_apply x 0).add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_cvec_apply x _))

instance spins_openPos : (Measure.pi fun _ : V => sigma m).IsOpenPosMeasure :=
  Measure.pi.isOpenPosMeasure (fun _ : V => sigma m)

theorem integral_pos_spins (f : (V → Sph m) → ℝ) (hf : Continuous f) (h0 : ∀ s, 0 ≤ f s)
    (s₀ : V → Sph m) (h1 : f s₀ ≠ 0) : 0 < ∫ s, f s ∂(Measure.pi fun _ : V => sigma m) :=
  hf.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace f) h0 h1

/-- The real bilinear form is bounded by one on the sphere. -/
theorem bform_real {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : R.transpose * R = 1)
    (s s' : Sph m) : ∃ b : ℝ, bform R (cvec s) (cvec s') = b ∧ |b| ≤ 1 := by
  let x : Fin (m + 2) → ℝ := fun j => (s : EuclideanSpace ℝ (Fin (m + 2))) j
  let z : Fin (m + 2) → ℝ := Fin.cons ((s' : EuclideanSpace ℝ (Fin (m + 2))) 0)
    fun i => ∑ j : Fin (m + 1), R i j * (s' : EuclideanSpace ℝ (Fin (m + 2))) j.succ
  have hn : ∀ s : Sph m, ∑ j, ((s : EuclideanSpace ℝ (Fin (m + 2))) j) ^ 2 = 1 := by
    intro s
    have h := s.2
    rw [mem_sphere_zero_iff_norm] at h
    rw [← EuclideanSpace.real_norm_sq_eq, h, one_pow]
  have hz : ∑ j, z j ^ 2 = 1 := by
    rw [← hn s', Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j =>
      ((s' : EuclideanSpace ℝ (Fin (m + 2))) j) ^ 2)]
    congr 1
    exact orth_sum hR fun j => (s' : EuclideanSpace ℝ (Fin (m + 2))) j.succ
  have hb : |∑ j, x j * z j| ≤ 1 * 1 := cs_cone zero_le_one zero_le_one
    (by rw [one_pow]; exact (hn s).le) (by rw [one_pow]; exact hz.le)
  rw [one_mul] at hb
  refine ⟨∑ j, x j * z j, ?_, hb⟩
  rw [bform, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Complex.ofReal_mul]; rfl
  · rw [Complex.ofReal_mul]
    show _ = _ * ((∑ j : Fin (m + 1), R i j * _ : ℝ) : ℂ)
    rw [Complex.ofReal_sum]; simp only [Complex.ofReal_mul]; rfl

theorem bform_e1 (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    bform R (cvec (e1S m)) (cvec (e1S m)) = 1 := by
  rw [bform, Fin.sum_univ_succ, actT_zero, cvec_e1]
  simp [cvec_e1]

end LeeYang
