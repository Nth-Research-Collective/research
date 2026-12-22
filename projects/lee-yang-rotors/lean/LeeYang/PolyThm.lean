import LeeYang.PolyAux

/-! The zero-free region for products of polynomial factors (Theorem 5.1). -/

open MvPolynomial Finset Filter Topology MeasureTheory

namespace LeeYang

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The data of a finite product of pair factors and field factors. -/
structure PData (m : ℕ) (V B S : Type*) where
  a : B → V
  b : B → V
  ε : B → ℝ
  R : B → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  k : B → ℕ
  x : S → V
  v : S → Fin (m + 1) → ℝ
  l : S → ℕ

/-- The conditions of Theorem 5.1. -/
structure PData.Good {B S : Type*} (d : PData m V B S) : Prop where
  hε0 : ∀ e, 0 ≤ d.ε e
  hε1 : ∀ e, d.ε e ≤ 1
  hR : ∀ e, (d.R e).transpose * d.R e = 1
  hv : ∀ j, ∑ i, d.v j i ^ 2 ≤ 1

variable {B S : Type*} [Fintype B] [Fintype S]

/-- The homogeneous integrand. -/
noncomputable def PData.F (d : PData m V B S) (ζ : S → ℂ) (z : ℂ) (y : V → Pt m) : ℂ :=
  (∏ e, hpair (d.R e) (d.ε e) (y (d.a e)) (y (d.b e)) ^ d.k e) *
    ∏ j, hfield (d.v j) (z * ζ j) (y (d.x j)) ^ d.l j

/-- The integrand on the real spheres. -/
noncomputable def PData.G (d : PData m V B S) (ζ : S → ℂ) (s : V → Sph m) : ℂ :=
  (∏ e, (1 + d.ε e * bform (d.R e) (cvec (s (d.a e))) (cvec (s (d.b e)))) ^ d.k e) *
    ∏ j, (1 + ζ j * gform (d.v j) (cvec (s (d.x j)))) ^ d.l j

omit [Fintype V] [DecidableEq V] in
theorem PData.F_onSphere (d : PData m V B S) (ζ : S → ℂ) (z : ℂ) (s : V → Sph m) :
    d.F ζ z (fun x => onSphere (s x)) = d.G (fun j => z * ζ j) s := by
  simp only [PData.F, PData.G, hpair, hfield]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  show ((1 : ℂ) * 1 + _) ^ _ = _
  rw [one_mul]; rfl

theorem PData.rep (d : PData m V B S) (ζ : S → ℂ) (z : ℂ) : ∃ n : V → ℕ, Rep n (d.F ζ z) :=
  ⟨_, (rep_prod univ fun e _ => (hpair_rep (d.a e) (d.b e) (d.R e) (d.ε e)).pow (d.k e)).mul
      (rep_prod univ fun j _ => (hfield_rep (d.x j) (d.v j) (z * ζ j)).pow (d.l j))⟩

omit [Fintype V] [DecidableEq V] in
theorem PData.cont (d : PData m V B S) (ζ : S → ℂ) :
    Continuous fun p : ℂ × (V → Pt m) => d.F ζ p.1 p.2 := by
  have h1 : ∀ e, Continuous fun p : ℂ × (V → Pt m) =>
      hpair (d.R e) (d.ε e) (p.2 (d.a e)) (p.2 (d.b e)) := by
    intro e
    have h2 : ∀ j, Continuous fun p : ℂ × (V → Pt m) =>
        actT (d.R e) (fun j => p.2 (d.b e) (some j)) j := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [actT_zero]; fun_prop
      · simp only [actT_succ]; fun_prop
    unfold hpair bform; fun_prop
  have h3 : ∀ j, Continuous fun p : ℂ × (V → Pt m) =>
      hfield (d.v j) (p.1 * ζ j) (p.2 (d.x j)) := by
    intro j; unfold hfield gform; fun_prop
  exact (continuous_finsetProd _ fun e _ => (h1 e).pow _).mul
    (continuous_finsetProd _ fun j _ => (h3 j).pow _)

omit [Fintype V] [DecidableEq V] in
theorem PData.diff (d : PData m V B S) (ζ : S → ℂ) (y : V → Pt m) :
    Differentiable ℂ fun z => d.F ζ z y := by
  unfold PData.F hfield; fun_prop

theorem PData.F_ne (d : PData m V B S) (hd : d.Good) (ζ : S → ℂ) (z : ℂ)
    (hz : ∀ j, 0 < (z * ζ j).re) (q : V → Fin (m + 1) → ℂ) (hq : ∀ x, Ball (q x)) :
    d.F ζ z (fun x => Xq (q x)) ≠ 0 :=
  mul_ne_zero
    (prod_ne_zero_iff.2 fun e _ => pow_ne_zero _
      (hpair_ne (hd.hR e) (hd.hε0 e) (hd.hε1 e) (hq _) (hq _)))
    (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hfield_ne (hd.hv j) (hz j) (hq _)))

/-- The integral after a dilation by `r`. -/
noncomputable def PData.g (d : PData m V B S) (ζ : S → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  ∫ s : V → Sph m, d.F ζ z (fun x => Tc r (onSphere (s x))) ∂(Measure.pi fun _ => sigma m)

omit [Fintype V] [DecidableEq V] in
theorem joint_arg : Continuous fun p : (ℝ × ℂ) × (V → Sph m) =>
    ((p.1.2, fun x => Tc p.1.1 (onSphere (p.2 x))) : ℂ × (V → Pt m)) := by
  refine (continuous_snd.comp continuous_fst).prodMk (continuous_pi fun x => ?_)
  have h1 : Continuous fun p : (ℝ × ℂ) × (V → Sph m) => onSphere (p.2 x) :=
    continuous_onSphere.comp ((continuous_apply x).comp continuous_snd)
  have h2 : Continuous fun p : (ℝ × ℂ) × (V → Sph m) => ((p.1.1, onSphere (p.2 x)) : ℝ × Pt m) :=
    (continuous_fst.comp continuous_fst).prodMk h1
  exact Continuous.comp (g := fun p : ℝ × Pt m => Tc p.1 p.2)
    (f := fun p : (ℝ × ℂ) × (V → Sph m) => ((p.1.1, onSphere (p.2 x)) : ℝ × Pt m)) continuous_Tc h2

omit [Fintype V] [DecidableEq V] in
theorem PData.joint (d : PData m V B S) (ζ : S → ℂ) : Continuous fun p : (ℝ × ℂ) × (V → Sph m) =>
    d.F ζ p.1.2 (fun x => Tc p.1.1 (onSphere (p.2 x))) :=
  Continuous.comp (g := fun p : ℂ × (V → Pt m) => d.F ζ p.1 p.2)
    (f := fun p : (ℝ × ℂ) × (V → Sph m) =>
      ((p.1.2, fun x => Tc p.1.1 (onSphere (p.2 x))) : ℂ × (V → Pt m))) (d.cont ζ) joint_arg

theorem PData.g_cont (d : PData m V B S) (ζ : S → ℂ) :
    Continuous fun p : ℝ × ℂ => d.g ζ p.1 p.2 :=
  cont_integral (T := ℝ × ℂ) (Measure.pi fun _ : V => sigma m)
    (F := fun p s => d.F ζ p.2 (fun x => Tc p.1 (onSphere (s x)))) (d.joint ζ)

theorem PData.g_diff (d : PData m V B S) (ζ : S → ℂ) (r : ℝ) : Differentiable ℂ (d.g ζ r) := by
  have h1 : Continuous fun p : ℂ × (V → Sph m) => (((r, p.1), p.2) : (ℝ × ℂ) × (V → Sph m)) := by
    fun_prop
  have h2 := Continuous.comp (g := fun p : (ℝ × ℂ) × (V → Sph m) =>
    d.F ζ p.1.2 (fun x => Tc p.1.1 (onSphere (p.2 x))))
    (f := fun p : ℂ × (V → Sph m) => (((r, p.1), p.2) : (ℝ × ℂ) × (V → Sph m))) (d.joint ζ) h1
  exact holo_integral (Measure.pi fun _ : V => sigma m)
    (F := fun z s => d.F ζ z (fun x => Tc r (onSphere (s x)))) h2 fun _ => d.diff ζ _

theorem PData.g_ne (d : PData m V B S) (hd : d.Good) (ζ : S → ℂ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (z : ℂ) (hz : ∀ j, 0 < (z * ζ j).re) : d.g ζ r z ≠ 0 := by
  obtain ⟨n, hn⟩ := d.rep ζ z
  refine multi_grace (hn.subst (TP m r) (TP_homog r)) fun q hq => ?_
  have h2 := d.F_ne hd ζ z hz (fun x i => (r : ℂ) * q x i) fun x => (hq x).shrink h0 h1
  have h3 : (fun x => Tc r (Xq (q x))) = fun x => Xq fun i => (r : ℂ) * q x i :=
    funext fun x => Tc_Xq r (q x)
  show d.F ζ z (fun x => Tc r (Xq (q x))) ≠ 0
  rw [h3]; exact h2

theorem PData.g_one (d : PData m V B S) (ζ : S → ℂ) (z : ℂ) :
    d.g ζ 1 z = ∫ s : V → Sph m, d.G (fun j => z * ζ j) s ∂(Measure.pi fun _ => sigma m) := by
  unfold PData.g
  simp only [Tc_one, PData.F_onSphere]

/-- Positivity at zero field. -/
theorem PData.zero_field (d : PData m V B S) (hd : d.Good) :
    ∫ s : V → Sph m, d.G (fun _ => 0) s ∂(Measure.pi fun _ => sigma m) ≠ 0 := by
  choose β hβ hβ1 using fun (e : B) (s s' : Sph m) => bform_real (hd.hR e) s s'
  have h6 : ∀ e, Continuous fun s : V → Sph m => β e (s (d.a e)) (s (d.b e)) := by
    intro e
    have h9 : (fun s : V → Sph m => β e (s (d.a e)) (s (d.b e))) = fun s =>
        (bform (d.R e) (cvec (s (d.a e))) (cvec (s (d.b e)))).re := by
      funext s; rw [hβ]; simp
    rw [h9]
    exact Complex.continuous_re.comp (continuous_bform _ _ _)
  have hpos := integral_pos_spins (V := V) (m := m)
    (fun s => ∏ e, (1 + d.ε e * β e (s (d.a e)) (s (d.b e))) ^ d.k e)
    (continuous_finsetProd _ fun e _ =>
      ((continuous_const.add (continuous_const.mul (h6 e))).pow _))
    (fun s => prod_nonneg fun e _ => pow_nonneg (by
      have := abs_le.1 (hβ1 e (s (d.a e)) (s (d.b e)))
      nlinarith [hd.hε0 e, hd.hε1 e]) _) (fun _ => e1S m) (by
      refine prod_ne_zero_iff.2 fun e _ => pow_ne_zero _ ?_
      have : β e (e1S m) (e1S m) = 1 := by
        have := hβ e (e1S m) (e1S m)
        rw [bform_e1] at this; exact_mod_cast this.symm
      rw [this]; have := hd.hε0 e; linarith)
  have h8 : ∀ s : V → Sph m, d.G (fun _ => 0) s =
      ((∏ e, (1 + d.ε e * β e (s (d.a e)) (s (d.b e))) ^ d.k e : ℝ) : ℂ) := by
    intro s; simp only [PData.G, hβ]; push_cast; simp
  simp only [h8]
  rw [integral_complex_ofReal]
  exact_mod_cast hpos.ne'

theorem isOpen_dir (ζ : S → ℂ) : IsOpen {z : ℂ | ∀ j, 0 < (z * ζ j).re} := by
  have : {z : ℂ | ∀ j, 0 < (z * ζ j).re} = ⋂ j, {z | 0 < (z * ζ j).re} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_mul_const _))

omit [Fintype S] in
theorem convex_dir (ζ : S → ℂ) : Convex ℝ {z : ℂ | ∀ j, 0 < (z * ζ j).re} := by
  intro z hz w hw p q hp hq hpq j
  have h1 := hz j
  have h2 := hw j
  have : ((p • z + q • w) * ζ j).re = p * (z * ζ j).re + q * (w * ζ j).re := by
    simp; ring
  rw [this]
  rcases hp.eq_or_lt with rfl | hp'
  · have : q = 1 := by linarith
    subst this; simpa using h2
  · have := mul_pos hp' h1; have := mul_nonneg hq h2.le; linarith

/-- An entire function that is a limit of functions without zeros in the directions of `ζ`, and is
not zero at the origin, has no zeros there. -/
theorem dir_conclude (ζ : S → ℂ) (hζ : ∀ j, 0 < (ζ j).re) {f : ℂ → ℂ} (hf : Continuous f)
    (h0 : f 0 ≠ 0) (h : ∀ z₀ ∈ {z : ℂ | ∀ j, 0 < (z * ζ j).re}, f z₀ = 0 →
      ∀ z ∈ {z : ℂ | ∀ j, 0 < (z * ζ j).re}, f z = 0) : f 1 ≠ 0 := by
  have hreal : ∀ t : ℝ, 0 < t → (t : ℂ) ∈ {z : ℂ | ∀ j, 0 < (z * ζ j).re} := by
    intro t ht j; rw [Complex.re_ofReal_mul]; exact mul_pos ht (hζ j)
  intro h1
  have h2 := h 1 (by simpa using hreal 1 one_pos) h1
  apply h0
  have h4 : Tendsto (fun t : ℝ => f (t : ℂ)) (𝓝[>] 0) (𝓝 (f ((0 : ℝ) : ℂ))) :=
    ((hf.comp Complex.continuous_ofReal).tendsto 0).mono_left nhdsWithin_le_nhds
  have h5 : Tendsto (fun t : ℝ => f (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h2 _ (hreal t ht)).symm)
  simpa using tendsto_nhds_unique h4 h5

/-- **Theorem 5.1** for bundled data. -/
theorem PData.main (d : PData m V B S) (hd : d.Good) (ζ : S → ℂ) (hζ : ∀ j, 0 < (ζ j).re) :
    ∫ s : V → Sph m, d.G ζ s ∂(Measure.pi fun _ => sigma m) ≠ 0 := by
  have h := dir_conclude ζ hζ (f := d.g ζ 1) (d.g_diff ζ 1).continuous
    (by rw [d.g_one]; simpa using d.zero_field hd)
    (fun z₀ hz₀ h0 => hurwitz_param (l := 𝓝[<] (1 : ℝ)) nhdsWithin_le_nhds (isOpen_dir ζ)
      (convex_dir ζ).isPreconnected (d.g_cont ζ) (d.g_diff ζ)
      (by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr z hz
        exact d.g_ne hd ζ hr.1 hr.2 z hz) hz₀ h0)
  rw [d.g_one] at h
  simpa using h

/-- **Theorem 5.1.**  Finite products of pair factors `1 + ε s·diag(1,R)s'` and field factors
`1 + ζ (1,iv)·s` have non-zero integral when all `Re ζ > 0`. -/
theorem poly_ne_zero (a b : B → V) (ε : B → ℝ) (hε0 : ∀ e, 0 ≤ ε e) (hε1 : ∀ e, ε e ≤ 1)
    (R : B → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hR : ∀ e, (R e).transpose * R e = 1)
    (k : B → ℕ) (x : S → V) (v : S → Fin (m + 1) → ℝ) (hv : ∀ j, ∑ i, v j i ^ 2 ≤ 1)
    (l : S → ℕ) (ζ : S → ℂ) (hζ : ∀ j, 0 < (ζ j).re) :
    ∫ s : V → Sph m, (∏ e, (1 + ε e * bform (R e) (cvec (s (a e))) (cvec (s (b e)))) ^ k e) *
      ∏ j, (1 + ζ j * gform (v j) (cvec (s (x j)))) ^ l j ∂(Measure.pi fun _ => sigma m) ≠ 0 :=
  (⟨a, b, ε, R, k, x, v, l⟩ : PData m V B S).main ⟨hε0, hε1, hR, hv⟩ ζ hζ

end LeeYang
