import LeeYang.PolyInt
import LeeYang.ImagZeros

/-! The partition function in the field `z c_x e₁` as a limit of even polynomials with imaginary
zeros. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem bform_one (s s' : Fin (m + 2) → ℂ) : bform 1 s s' = dot s s' := by
  have := dot_eq_aform (m := m) 1 s s'
  rw [Complex.ofReal_one, one_mul, one_smul] at this
  rw [this, bform_eq, aform, Complex.ofReal_one, one_mul]

/-- The isotropic model as a family of bonds. -/
noncomputable def isoData (m : ℕ) (J : V → V → ℝ) : CData m V (V × V) V :=
  ⟨Prod.fst, Prod.snd, fun p => if p.1 = p.2 then 0 else 1 / 2 * J p.1 p.2, fun _ => 1, id,
    fun _ _ => 0⟩

theorem isoData_good {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) : (isoData m J).Good := by
  refine ⟨fun p => ?_, fun _ => by simp [isoData], fun _ => by simp [isoData]⟩
  show 0 ≤ (if p.1 = p.2 then (0 : ℝ) else 1 / 2 * J p.1 p.2)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (hJ _ _)

/-- The field `z c_x e₁`. -/
def lineField (m : ℕ) (c : V → ℝ) (z : ℂ) : V → Fin (m + 2) → ℂ :=
  fun x j => z * c x * (if j = 0 then 1 else 0)

theorem isoData_Z (J : V → V → ℝ) (c : V → ℝ) (z : ℂ) :
    (isoData m J).Z (fun x => z * c x) = Zrot J (lineField m c z) := by
  unfold CData.Z Zrot
  congr 1; funext s; congr 1
  rw [CData.H]
  congr 1
  · rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    show (((if x = y then (0 : ℝ) else 1 / 2 * J x y : ℝ)) : ℂ) *
      bform 1 (cvec (s x)) (cvec (s y)) = _
    rw [bform_one]
    split_ifs <;> push_cast <;> ring
  · refine sum_congr rfl fun x _ => ?_
    show z * c x * gform (fun _ => 0) (cvec (s x)) = _
    simp [gform, dot, lineField]

theorem line_approx (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x) :
    ∃ (p : ℕ → Polynomial ℂ), (∀ᶠ M in atTop, ∃ A : Multiset ℝ, (∀ a ∈ A, 0 ≤ a) ∧
      (p M).eval 0 ≠ 0 ∧ ∀ z, (p M).eval z = LP ((p M).eval 0) A z) ∧
      TendstoLocallyUniformlyOn (fun M z => (p M).eval z) (fun z => Zrot J (lineField m c z))
        atTop Set.univ := by
  set d := isoData m J with hd
  have hg : d.Good := isoData_good hJ
  have hI : ∀ (M : ℕ) (z : ℂ), d.I M (fun x => z * c x) = ∫ s : V → Sph m,
      (∏ e : V × V, (1 + ((d.c e / M : ℝ) : ℂ) * dot (cvec (s e.1)) (cvec (s e.2))) ^ M) *
      ∏ x, (1 + z * ((c x / M : ℝ) : ℂ) * cvec (s x) 0) ^ M ∂(Measure.pi fun _ => sigma m) := by
    intro M z
    unfold CData.I
    congr 1; funext s
    show (∏ e : V × V, (1 + ((d.c e / M : ℝ) : ℂ) * bform 1 _ _) ^ M) *
      ∏ x, (1 + z * c x / M * gform (fun _ => 0) (cvec (s x))) ^ M = _
    simp only [bform_one]
    congr 1
    refine prod_congr rfl fun x _ => ?_
    simp only [gform]; push_cast; simp; ring
  have hpoly : ∀ M : ℕ, ∃ p : Polynomial ℂ, ∀ z, p.eval z = d.I M (fun x => z * c x) := by
    intro M
    have h1 : PolyC fun (z : ℂ) (s : V → Sph m) =>
        (∏ e : V × V, (1 + ((d.c e / M : ℝ) : ℂ) * dot (cvec (s e.1)) (cvec (s e.2))) ^ M) *
        ∏ x, (1 + z * ((c x / M : ℝ) : ℂ) * cvec (s x) 0) ^ M := by
      refine PolyC.mul (polyC_const (continuous_finsetProd _ fun e _ => ?_))
        (polyC_prod _ fun x _ => PolyC.pow ?_ M)
      · simp only [← bform_one]
        exact (continuous_const.add (continuous_const.mul (continuous_bform _ _ _))).pow _
      · exact (polyC_lin (a := fun _ : V → Sph m => 1) (b := fun s => ((c x / M : ℝ) : ℂ) * cvec (s x) 0)
          continuous_const (continuous_const.mul (continuous_cvec_apply x 0))).congr
          fun z s => by ring
    obtain ⟨p, hp⟩ := h1.integral
    exact ⟨p, fun z => by rw [hp, hI]⟩
  choose p hp using hpoly
  refine ⟨p, ?_, ?_⟩
  · filter_upwards [d.good_P hg] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM.1
    have hne : (p M).eval 0 ≠ 0 := by
      rw [hp]
      have h1 := (d.P M).zero_field hM.2
      unfold CData.I
      simpa using h1
    obtain ⟨A, h1, h2⟩ := even_poly_form (p M) (fun z => by
      rw [hp, hp, hI, hI]
      rw [← spins_map (V := V) (m := m) (LinearIsometryEquiv.neg ℝ) (F := fun s =>
        (∏ e : V × V, (1 + ((d.c e / M : ℝ) : ℂ) * dot (cvec (s e.1)) (cvec (s e.2))) ^ M) *
        ∏ x, (1 + z * ((c x / M : ℝ) : ℂ) * cvec (s x) 0) ^ M)]
      · congr 1; funext s
        simp only [cvec_neg, dot_neg_neg]
        congr 1
        exact prod_congr rfl fun x _ => by ring
      · refine (continuous_finsetProd _ fun e _ => ?_).mul (continuous_finsetProd _ fun x _ => ?_)
        · simp only [← bform_one]
          exact (continuous_const.add (continuous_const.mul (continuous_bform _ _ _))).pow _
        · exact (continuous_const.add (continuous_const.mul (continuous_cvec_apply x 0))).pow _)
      hne (fun z hz => by
        rw [hp, hI] at hz
        exact finite_zeros (m := m) (fun e : V × V => e.1) (fun e => e.2) (fun e => d.c e / M)
          hM.2.hε0 hM.2.hε1 (fun _ => M) (fun x => c x / M) (fun x => div_nonneg (hc x) hM'.le)
          (fun _ => M) z hz)
    exact ⟨A, h1, hne, h2⟩
  · have h1 := d.tlu hg (fun x => (c x : ℂ)) Set.univ
    simp only [← hp] at h1
    refine h1.congr_right fun z _ => ?_
    exact isoData_Z J c z

end LeeYang
