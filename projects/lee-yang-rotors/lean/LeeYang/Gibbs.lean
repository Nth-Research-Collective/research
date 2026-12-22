import LeeYang.Line
import LeeYang.LogLim

/-! Gibbs expectations and their derivatives in the field. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- The real coordinates of a spin. -/
noncomputable def co (s : Sph m) (j : Fin (m + 2)) : ℝ :=
  (s : EuclideanSpace ℝ (Fin (m + 2))) j

/-- The real exponent of the Boltzmann weight. -/
noncomputable def Er (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (s : V → Sph m) : ℝ :=
  1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * ∑ j, co (s x) j * co (s y) j) +
    ∑ x, ∑ j, h x j * co (s x) j

/-- The expectation in a real field. -/
noncomputable def gibbs (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (A : (V → Sph m) → ℝ) : ℝ :=
  (∫ s, A s * Real.exp (Er J h s) ∂(Measure.pi fun _ => sigma m)) /
    ∫ s, Real.exp (Er J h s) ∂(Measure.pi fun _ => sigma m)

/-- The complex exponent of the Boltzmann weight. -/
noncomputable def Ec (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (s : V → Sph m) : ℂ :=
  1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * dot (cvec (s x)) (cvec (s y))) +
    ∑ x, dot (h x) (cvec (s x))

theorem Zrot_def (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) :
    Zrot J h = ∫ s, Complex.exp (Ec J h s) ∂(Measure.pi fun _ : V => sigma m) := rfl

/-- The expectation in a complex field, `⟨A⟩_h = Z(h)⁻¹ ∫ A e^{…}`. -/
noncomputable def exC (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (A : (V → Sph m) → ℂ) : ℂ :=
  (∫ s, A s * Complex.exp (Ec J h s) ∂(Measure.pi fun _ => sigma m)) / Zrot J h

theorem cvec_co (s : Sph m) (j : Fin (m + 2)) : cvec s j = (co s j : ℂ) := rfl

theorem Ec_real (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (s : V → Sph m) :
    Ec J (fun x j => (h x j : ℂ)) s = (Er J h s : ℂ) := by
  unfold Ec Er dot
  simp only [cvec_co]
  push_cast
  congr 2
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem continuous_co (x : V) (j : Fin (m + 2)) : Continuous fun s : V → Sph m => co (s x) j := by
  unfold co; fun_prop

theorem Er_cont (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) :
    Continuous fun s : V → Sph m => Er J h s := by
  unfold Er
  refine (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    ?_)).add (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_co x j))
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_co x j).mul (continuous_co y j))

theorem Ec_cont (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) :
    Continuous fun s : V → Sph m => Ec J h s := by
  unfold Ec
  refine (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    ?_)).add (continuous_finsetSum _ fun x _ => continuous_dot _ x)
  split_ifs
  · exact continuous_const
  · unfold dot
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_cvec_apply x j).mul (continuous_cvec_apply y j))

theorem Zr_pos (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) :
    0 < ∫ s : V → Sph m, Real.exp (Er J h s) ∂(Measure.pi fun _ => sigma m) :=
  integral_pos_spins _ (Real.continuous_exp.comp (Er_cont J h)) (fun _ => (Real.exp_pos _).le)
    (fun _ => e1S m) (Real.exp_pos _).ne'

theorem Zrot_real (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) :
    Zrot J (fun x j => (h x j : ℂ)) =
      ((∫ s : V → Sph m, Real.exp (Er J h s) ∂(Measure.pi fun _ => sigma m) : ℝ) : ℂ) := by
  rw [Zrot_def, ← integral_complex_ofReal]
  congr 1; funext s; rw [Ec_real, Complex.ofReal_exp]

theorem Zrot_real_ne (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) :
    Zrot J (fun x j => (h x j : ℂ)) ≠ 0 := by
  rw [Zrot_real]; exact Complex.ofReal_ne_zero.2 (Zr_pos J h).ne'

/-- Real and complex expectations agree. -/
theorem exC_real (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (A : (V → Sph m) → ℝ) :
    exC J (fun x j => (h x j : ℂ)) (fun s => (A s : ℂ)) = (gibbs J h A : ℂ) := by
  unfold exC gibbs
  rw [Zrot_real, Complex.ofReal_div]
  congr 1
  rw [← integral_complex_ofReal]
  congr 1; funext s; rw [Ec_real]; push_cast; rfl

/-- Derivative of a weighted integral when the field moves along a line. -/
theorem hasDerivAt_field (J : V → V → ℝ) (h k : V → Fin (m + 2) → ℂ) {A : (V → Sph m) → ℂ}
    (hA : Continuous A) (z : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ s, A s * Complex.exp (Ec J (fun x j => h x j + z * k x j) s)
        ∂(Measure.pi fun _ : V => sigma m))
      (∫ s, (A s * ∑ x, dot (k x) (cvec (s x))) *
        Complex.exp (Ec J (fun x j => h x j + z * k x j) s) ∂(Measure.pi fun _ : V => sigma m)) z := by
  have he : ∀ (z : ℂ) s, Ec J (fun x j => h x j + z * k x j) s =
      Ec J h s + z * ∑ x, dot (k x) (cvec (s x)) := by
    intro z s
    have h1 : ∑ x, dot (fun j => h x j + z * k x j) (cvec (s x)) =
        ∑ x, dot (h x) (cvec (s x)) + z * ∑ x, dot (k x) (cvec (s x)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold dot
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    unfold Ec
    rw [h1, add_assoc]
  have hS : Continuous fun s : V → Sph m => ∑ x, dot (k x) (cvec (s x)) :=
    continuous_finsetSum _ fun x _ => continuous_dot _ x
  have hE : Continuous fun p : ℂ × (V → Sph m) =>
      Complex.exp (Ec J h p.2 + p.1 * ∑ x, dot (k x) (cvec (p.2 x))) :=
    Complex.continuous_exp.comp (((Ec_cont J h).comp continuous_snd).add
      (continuous_fst.mul (hS.comp continuous_snd)))
  simp only [he]
  refine hasDerivAt_param (Measure.pi fun _ : V => sigma m)
    (F := fun z s => A s * Complex.exp (Ec J h s + z * ∑ x, dot (k x) (cvec (s x))))
    (F' := fun z s => (A s * ∑ x, dot (k x) (cvec (s x))) *
      Complex.exp (Ec J h s + z * ∑ x, dot (k x) (cvec (s x))))
    ((hA.comp continuous_snd).mul hE)
    (((hA.comp continuous_snd).mul (hS.comp continuous_snd)).mul hE) (fun s z => ?_) z
  have h1 : HasDerivAt (fun z : ℂ => Ec J h s + z * ∑ x, dot (k x) (cvec (s x)))
      (∑ x, dot (k x) (cvec (s x))) z := by
    simpa using ((hasDerivAt_id z).mul_const (∑ x, dot (k x) (cvec (s x)))).const_add (Ec J h s)
  exact (h1.cexp.const_mul (A s)).congr_deriv (by ring)

/-! ### The line `t c_x e₁` -/

/-- The random variable `S = ∑ c_x s_{x,1}`. -/
noncomputable def Sc (c : V → ℝ) (s : V → Sph m) : ℝ := ∑ x, c x * co (s x) 0

/-- The real field `t c_x e₁`. -/
def rline (m : ℕ) (c : V → ℝ) (t : ℝ) : V → Fin (m + 2) → ℝ :=
  fun x j => t * c x * (if j = 0 then 1 else 0)

theorem rline_c (c : V → ℝ) (t : ℝ) :
    (fun x j => ((rline m c t x j : ℝ) : ℂ)) = lineField m c t := by
  funext x j; unfold rline lineField; push_cast; split_ifs <;> simp

theorem Sc_cont (c : V → ℝ) : Continuous fun s : V → Sph m => Sc c s := by
  unfold Sc; exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_co x 0)

/-- `F(z) = Z(z c e₁)`. -/
noncomputable def Fl (m : ℕ) (J : V → V → ℝ) (c : V → ℝ) (z : ℂ) : ℂ := Zrot J (lineField m c z)

theorem Fl_iter (J : V → V → ℝ) (c : V → ℝ) (k : ℕ) :
    iteratedDeriv k (Fl m J c) = fun z => ∫ s : V → Sph m, (Sc c s : ℂ) ^ k *
      Complex.exp (Ec J (lineField m c z) s) ∂(Measure.pi fun _ => sigma m) := by
  induction k with
  | zero => funext z; simp [Fl, Zrot_def]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h1 := hasDerivAt_field J (fun _ _ => (0 : ℂ)) (lineField m c 1)
      (A := fun s : V → Sph m => (Sc c s : ℂ) ^ k)
      ((Complex.continuous_ofReal.comp (Sc_cont c)).pow k) z
    have h2 : ∀ z : ℂ, (fun (x : V) (j : Fin (m + 2)) => (0 : ℂ) + z * lineField m c 1 x j) =
        lineField m c z := by intro z; funext x j; unfold lineField; ring
    have h3 : ∀ s : V → Sph m, ∑ x, dot (lineField m c 1 x) (cvec (s x)) = (Sc c s : ℂ) := by
      intro s; unfold Sc; push_cast
      exact sum_congr rfl fun x _ => by simp [dot, lineField, cvec_co]
    simp only [h2, h3, ← pow_succ] at h1
    exact h1.deriv

theorem Fl_real (J : V → V → ℝ) (c : V → ℝ) (t : ℝ) : Fl m J c t ≠ 0 := by
  unfold Fl; rw [← rline_c]; exact Zrot_real_ne J _

/-- Moments as derivatives. -/
theorem Fl_moment (J : V → V → ℝ) (c : V → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (Fl m J c) t / Fl m J c t =
      (gibbs J (rline m c t) (fun s => Sc c s ^ k) : ℂ) := by
  rw [← exC_real, Fl_iter, exC, rline_c]
  simp only [Complex.ofReal_pow]; rfl

theorem Fl_limit (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x) :
    ∃ p, LYLimit p (Fl m J c) := by
  obtain ⟨p, h1, h2⟩ := line_approx (m := m) J hJ c hc
  exact ⟨fun M z => (p M).eval z, h1, h2, by have := Fl_real (m := m) J c 0; simpa using this⟩

theorem Fl_logDeriv (J : V → V → ℝ) (c : V → ℝ) (t : ℝ) :
    logDeriv (Fl m J c) t = (gibbs J (rline m c t) (Sc c) : ℂ) := by
  have := Fl_moment (m := m) J c 1 t
  rw [iteratedDeriv_one] at this
  simpa [logDeriv_apply] using this

end LeeYang
