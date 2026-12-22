import LeeYang.Gibbs

/-! Corollary 1.4 (a) and (b). -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- The uniform field `t e₁`. -/
def unif (m : ℕ) (V : Type u) (t : ℝ) : V → Fin (m + 2) → ℝ := fun _ j => if j = 0 then t else 0

omit [Fintype V] [DecidableEq V] in
theorem rline_one (t : ℝ) : rline m (fun _ : V => 1) t = unif m V t := by
  funext x j; unfold rline unif; split_ifs <;> simp

/-- The magnetization `M(t) = ∑ₓ ⟨s_{x,1}⟩`. -/
noncomputable def mag (m : ℕ) (J : V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, gibbs J (unif m V t) fun s => co (s x) 0

/-- The transverse susceptibility `χ_⊥ = ∑_{x,y} ⟨s_{x,2} s_{y,2}⟩`. -/
noncomputable def chiPerp (m : ℕ) (J : V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, ∑ y, gibbs J (unif m V t) fun s => co (s x) (Fin.succ 0) * co (s y) (Fin.succ 0)

theorem integrable_spins_real {F : (V → Sph m) → ℝ} (hF : Continuous F) :
    Integrable F (Measure.pi fun _ => sigma m) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable K (Eventually.of_forall fun s => hK s trivial)

theorem gibbs_sum {ι : Type*} (t : Finset ι) (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ)
    {A : ι → (V → Sph m) → ℝ} (hA : ∀ i, Continuous (A i)) :
    gibbs J h (fun s => ∑ i ∈ t, A i s) = ∑ i ∈ t, gibbs J h (A i) := by
  unfold gibbs
  rw [← sum_div]
  congr 1
  simp only [sum_mul]
  exact integral_finsetSum _ fun i _ =>
    integrable_spins_real ((hA i).mul (Real.continuous_exp.comp (Er_cont J h)))

theorem mag_eq (J : V → V → ℝ) (t : ℝ) :
    mag m J t = (logDeriv (Fl m J fun _ => 1) t).re := by
  rw [Fl_logDeriv, Complex.ofReal_re, rline_one, mag, ← gibbs_sum _ _ _ fun x => continuous_co x 0]
  congr 1; funext s; simp [Sc]

theorem mag_diff (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (t : ℝ) :
    DifferentiableAt ℝ (mag m J) t := by
  obtain ⟨p, hp⟩ := Fl_limit (m := m) J hJ (fun _ => 1) fun _ => zero_le_one
  have h1 : DifferentiableAt ℂ (logDeriv (Fl m J fun _ => 1)) t := by
    have h2 : AnalyticAt ℂ (Fl m J fun _ => 1) t := hp.diff.analyticAt _
    exact (h2.deriv.div h2 (Fl_real J _ t)).differentiableAt
  have h3 : mag m J = fun t : ℝ => (logDeriv (Fl m J fun _ => 1) t).re := funext (mag_eq J)
  rw [h3]
  exact (h1.hasDerivAt.real_of_complex).differentiableAt

/-- **Corollary 1.4(a)**, first part: `M(t)/t` is non-increasing for `t > 0`. -/
theorem mag_div_antitone (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) :
    AntitoneOn (fun t => mag m J t / t) (Set.Ioi 0) := by
  obtain ⟨p, hp⟩ := Fl_limit (m := m) J hJ (fun _ => 1) fun _ => zero_le_one
  intro x hx y _ hxy
  have h := hp.mono hx hxy (Fl_real J _ x) (Fl_real J _ y)
  have e : ∀ t : ℝ, mag m J t / t = (logDeriv (Fl m J fun _ => 1) t / t).re := by
    intro t; rw [mag_eq, Complex.div_ofReal_re]
  simp only [e]; exact h

/-- **Corollary 1.4(a)**: `χ_∥ = M' ≤ M(t)/t`. -/
theorem chi_par_le (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) {t : ℝ} (ht : 0 < t) :
    deriv (mag m J) t ≤ mag m J t / t := by
  have h1 := (mag_diff (m := m) J hJ t).hasDerivAt
  have h2 : HasDerivAt (fun t => mag m J t / t) ((deriv (mag m J) t * t - mag m J t * 1) / t ^ 2) t :=
    h1.div (hasDerivAt_id t) ht.ne'
  have h3 : (deriv (mag m J) t * t - mag m J t * 1) / t ^ 2 ≤ 0 := by
    have h4 := (mag_div_antitone (m := m) J hJ).derivWithin_nonpos (x := t)
    rwa [h2.hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt ht)] at h4
  have h5 : deriv (mag m J) t * t - mag m J t * 1 ≤ 0 := by
    by_contra hcon
    exact absurd h3 (not_le.2 (div_pos (not_le.1 hcon) (by positivity)))
  rw [le_div_iff₀ ht]; linarith

/-! ### The transverse susceptibility -/

theorem co_rot {i j : Fin (m + 2)} (hij : i ≠ j) (θ : ℝ) (s : Sph m) (k : Fin (m + 2)) :
    co (sphMap (rotIso hij θ) s) k = rotFun i j θ (co s) k := rfl

theorem co_dot_iso (U : (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))))
    (s s' : Sph m) : ∑ j, co (sphMap U s) j * co (sphMap U s') j = ∑ j, co s j * co s' j := by
  have h := U.inner_map_map (s' : EuclideanSpace ℝ (Fin (m + 2))) (s : EuclideanSpace ℝ (Fin (m + 2)))
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  exact h

/-- The Ward identity `M(t) = t χ_⊥(t)`. -/
theorem ward (J : V → V → ℝ) (t : ℝ) : mag m J t = t * chiPerp m J t := by
  classical
  have h01 : (0 : Fin (m + 2)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm
  let P : (V → Sph m) → ℝ := fun s =>
    1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * ∑ j, co (s x) j * co (s y) j)
  let S1 : (V → Sph m) → ℝ := fun s => ∑ x, co (s x) 0
  let S2 : (V → Sph m) → ℝ := fun s => ∑ x, co (s x) (Fin.succ 0)
  have hS1 : Continuous S1 := continuous_finsetSum _ fun x _ => continuous_co x 0
  have hS2 : Continuous S2 := continuous_finsetSum _ fun x _ => continuous_co x _
  have hE : ∀ s, Er J (unif m V t) s = P s + t * S1 s := by
    intro s
    unfold Er; congr 1
    rw [mul_sum]; exact sum_congr rfl fun x _ => by simp [unif]
  have hP : Continuous P := by
    have : P = fun s => Er J (unif m V t) s - t * S1 s := by funext s; rw [hE]; ring
    rw [this]; exact (Er_cont J _).sub (continuous_const.mul hS1)
  -- the rotated integral, as an entire function of the angle
  let F : ℂ → (V → Sph m) → ℂ := fun θ s =>
    (Complex.cos θ * S2 s + Complex.sin θ * S1 s) *
      Complex.exp (P s + t * (Complex.cos θ * S1 s - Complex.sin θ * S2 s))
  let F' : ℂ → (V → Sph m) → ℂ := fun θ s =>
    (-Complex.sin θ * S2 s + Complex.cos θ * S1 s) *
      Complex.exp (P s + t * (Complex.cos θ * S1 s - Complex.sin θ * S2 s)) +
    (Complex.cos θ * S2 s + Complex.sin θ * S1 s) *
      (Complex.exp (P s + t * (Complex.cos θ * S1 s - Complex.sin θ * S2 s)) *
        (t * (-Complex.sin θ * S1 s - Complex.cos θ * S2 s)))
  have hFd := hasDerivAt_param (Measure.pi fun _ : V => sigma m) (F := F) (F' := F')
    (by simp only [F]; fun_prop) (by simp only [F']; fun_prop) (fun s θ => by
      have a1 : HasDerivAt (fun θ : ℂ => Complex.cos θ * S2 s + Complex.sin θ * S1 s)
          (-Complex.sin θ * S2 s + Complex.cos θ * S1 s) θ :=
        ((Complex.hasDerivAt_cos θ).mul_const _).add ((Complex.hasDerivAt_sin θ).mul_const _)
      have a2 : HasDerivAt (fun θ : ℂ => (P s : ℂ) + t * (Complex.cos θ * S1 s - Complex.sin θ * S2 s))
          (t * (-Complex.sin θ * S1 s - Complex.cos θ * S2 s)) θ :=
        ((((Complex.hasDerivAt_cos θ).mul_const _).sub
          ((Complex.hasDerivAt_sin θ).mul_const _)).const_mul _).const_add _
      exact a1.mul a2.cexp) 0
  have hconst : ∀ θ : ℝ, ∫ s, F θ s ∂(Measure.pi fun _ : V => sigma m) =
      ∫ s, F 0 s ∂(Measure.pi fun _ : V => sigma m) := by
    intro θ
    have hF0 : Continuous (F 0) := by simp only [F]; fun_prop
    rw [← spins_map (rotIso h01 θ) hF0]
    congr 1; funext s
    have r1 : S1 (fun x => sphMap (rotIso h01 θ) (s x)) = Real.cos θ * S1 s - Real.sin θ * S2 s := by
      simp only [S1, S2, co_rot, rotFun, if_neg h01, if_true, sum_sub_distrib, ← mul_sum]
    have r2 : S2 (fun x => sphMap (rotIso h01 θ) (s x)) = Real.cos θ * S2 s + Real.sin θ * S1 s := by
      simp only [S1, S2, co_rot, rotFun, if_true, sum_add_distrib, ← mul_sum]
    have r3 : P (fun x => sphMap (rotIso h01 θ) (s x)) = P s := by
      simp only [P, co_dot_iso]
    simp only [F, r1, r2, r3, Complex.cos_zero, Complex.sin_zero]
    push_cast; ring_nf
  have hz : ∫ s, F' 0 s ∂(Measure.pi fun _ : V => sigma m) = 0 := by
    have h1 := hFd.comp_ofReal (z := 0)
    have h2 : (fun θ : ℝ => ∫ s, F θ s ∂(Measure.pi fun _ : V => sigma m)) = fun _ =>
        ∫ s, F 0 s ∂(Measure.pi fun _ : V => sigma m) := funext hconst
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hF'0 : ∀ s, F' 0 s = (((S1 s - t * (S2 s * S2 s)) * Real.exp (Er J (unif m V t) s) : ℝ) : ℂ) := by
    intro s; rw [hE]; simp only [F', Complex.cos_zero, Complex.sin_zero]; push_cast; ring_nf
  simp only [hF'0] at hz
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  have hexp := Real.continuous_exp.comp (Er_cont J (unif m V t))
  have hz2 : ∫ s, S1 s * Real.exp (Er J (unif m V t) s) ∂(Measure.pi fun _ : V => sigma m) =
      t * ∫ s, (S2 s * S2 s) * Real.exp (Er J (unif m V t) s) ∂(Measure.pi fun _ : V => sigma m) := by
    rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub]
    · rw [← hz]; congr 1; funext s; ring
    · exact integrable_spins_real (hS1.mul hexp)
    · exact (integrable_spins_real ((hS2.mul hS2).mul hexp)).const_mul _
  have g1 : mag m J t = gibbs J (unif m V t) S1 := (gibbs_sum _ _ _ fun x => continuous_co x 0).symm
  have g2 : chiPerp m J t = gibbs J (unif m V t) fun s => S2 s * S2 s := by
    unfold chiPerp
    have : (fun s : V → Sph m => S2 s * S2 s) = fun s => ∑ x, ∑ y,
        co (s x) (Fin.succ 0) * co (s y) (Fin.succ 0) := by funext s; exact sum_mul_sum _ _ _ _
    have hc : ∀ x y : V, Continuous fun s : V → Sph m =>
        co (s x) (Fin.succ 0) * co (s y) (Fin.succ 0) := fun x y =>
      (continuous_co x _).mul (continuous_co y _)
    rw [this, gibbs_sum univ J (unif m V t) (A := fun x s => ∑ y,
      co (s x) (Fin.succ 0) * co (s y) (Fin.succ 0)) fun x => continuous_finsetSum _ fun y _ => hc x y]
    exact sum_congr rfl fun x _ => (gibbs_sum univ J (unif m V t)
      (A := fun y s => co (s x) (Fin.succ 0) * co (s y) (Fin.succ 0)) fun y => hc x y).symm
  rw [g1, g2]; unfold gibbs; rw [hz2, mul_div_assoc]

/-- **Corollary 1.4(a)**: `χ_⊥ = M(t)/t`. -/
theorem chi_perp_eq (J : V → V → ℝ) {t : ℝ} (ht : 0 < t) : chiPerp m J t = mag m J t / t := by
  rw [ward]; field_simp

/-! ### Cumulants and moments -/

/-- The cumulants of `S = ∑ c_x s_{x,1}` in zero field. -/
noncomputable def cumulant (m : ℕ) (J : V → V → ℝ) (c : V → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => Real.log (gibbs J (fun _ _ => 0) fun s : V → Sph m =>
    Real.exp (t * Sc c s))) 0

theorem rline_zero (c : V → ℝ) : rline m c 0 = fun _ _ => 0 := by
  funext x j; simp [rline]

theorem gen_eq (J : V → V → ℝ) (c : V → ℝ) (t : ℝ) :
    ((gibbs J (fun _ _ => 0) fun s : V → Sph m => Real.exp (t * Sc c s) : ℝ) : ℂ) =
      Fl m J c t / Fl m J c 0 := by
  have h0 : Fl m J c 0 = Zrot J (fun x j => ((rline m c 0 x j : ℝ) : ℂ)) := by
    rw [rline_c]; simp [Fl]
  have h1 : Fl m J c t = Zrot J (fun x j => ((rline m c t x j : ℝ) : ℂ)) := by rw [rline_c]; rfl
  rw [h0, h1, Zrot_real, Zrot_real, ← Complex.ofReal_div, rline_zero]
  unfold gibbs
  congr 2; congr 1; funext s
  rw [← Real.exp_add]; congr 1
  unfold Er rline Sc
  rw [mul_sum]
  have : ∀ x, ∑ j, t * c x * (if j = 0 then 1 else 0) * co (s x) j = t * (c x * co (s x) 0) := by
    intro x; simp; ring
  simp only [this]; simp; ring

/-- Derivatives of a real function that is the restriction of a holomorphic one. -/
theorem iter_real {U : Set ℂ} (hU : IsOpen U) (hR : ∀ t : ℝ, (t : ℂ) ∈ U) {G : ℂ → ℂ} {g : ℝ → ℝ}
    (hG : DifferentiableOn ℂ G U) (hg : ∀ t : ℝ, (g t : ℂ) = G t) (n : ℕ) (t : ℝ) :
    ((iteratedDeriv n g t : ℝ) : ℂ) = iteratedDeriv n G t := by
  induction n generalizing G g with
  | zero => simpa using hg t
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih (hG.deriv hU) fun t => ?_
    have h1 := ((hG.differentiableAt (hU.mem_nhds (hR t))).hasDerivAt).comp_ofReal
    have h2 : (fun t : ℝ => G t) = fun t => (g t : ℂ) := funext fun t => (hg t).symm
    rw [h2] at h1
    have h3 : HasDerivAt g (deriv G t).re t := by
      exact (Complex.reCLM.hasFDerivAt (x := (g t : ℂ))).comp_hasDerivAt t h1
    have h4 := h3.ofReal_comp
    rw [h3.deriv]; exact h4.unique h1

theorem cumulant_succ (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x)
    (n : ℕ) : cumulant m J c (n + 1) = (iteratedDeriv n (logDeriv (Fl m J c)) 0).re := by
  obtain ⟨p, hp⟩ := Fl_limit (m := m) J hJ c hc
  set F := Fl m J c with hF
  let g : ℝ → ℝ := fun t => gibbs J (fun _ _ => 0) fun s : V → Sph m => Real.exp (t * Sc c s)
  have hg : ∀ t : ℝ, (g t : ℂ) = F t / F 0 := gen_eq J c
  have hF0 : F 0 ≠ 0 := hp.ne
  have hgne : ∀ t, g t ≠ 0 := fun t h => by
    have := hg t; rw [h] at this
    exact div_ne_zero (Fl_real J c t) hF0 (by simpa using this.symm)
  have hd : ∀ t : ℝ, HasDerivAt g (deriv F t / F 0).re t := by
    intro t
    have h1 := (((hp.diff t).hasDerivAt).div_const (F 0)).comp_ofReal
    have h2 : (fun t : ℝ => F t / F 0) = fun t => (g t : ℂ) := funext fun t => (hg t).symm
    rw [h2] at h1
    exact (Complex.reCLM.hasFDerivAt (x := (g t : ℂ))).comp_hasDerivAt t h1
  have hd2 : ∀ t : ℝ, ((deriv F t / F 0).re : ℂ) = deriv F t / F 0 := by
    intro t
    have h1 := (((hp.diff t).hasDerivAt).div_const (F 0)).comp_ofReal
    have h2 : (fun t : ℝ => F t / F 0) = fun t => (g t : ℂ) := funext fun t => (hg t).symm
    rw [h2] at h1
    exact (hd t).ofReal_comp.unique h1
  unfold cumulant
  rw [iteratedDeriv_succ']
  have hU : IsOpen {z | F z ≠ 0} := isOpen_ne_fun hp.diff.continuous continuous_const
  have hlog : DifferentiableOn ℂ (logDeriv F) {z | F z ≠ 0} := fun z hz =>
    ((((hp.diff.analyticAt z).deriv).div (hp.diff.analyticAt z) hz).differentiableAt).differentiableWithinAt
  have h3 := iter_real hU (fun t => Fl_real J c t) hlog
    (g := deriv fun t : ℝ => Real.log (g t)) (fun t => by
      rw [((hd t).log (hgne t)).deriv]
      rw [Complex.ofReal_div, hd2, hg, logDeriv_apply]
      field_simp) n 0
  rw [Complex.ofReal_zero] at h3
  rw [← h3, Complex.ofReal_re]

/-- **Corollary 1.4(b)**, signs: `(-1)^{n-1} u_{2n}(S) ≥ 0` for `n ≥ 1`. -/
theorem cumulant_sign (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x)
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ (-1) ^ (n - 1) * cumulant m J c (2 * n) := by
  obtain ⟨p, hp⟩ := Fl_limit (m := m) J hJ c hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := hp.cumulant_sign k
  rw [show 2 * (1 + k) = (2 * k + 1) + 1 by ring, cumulant_succ J hJ c hc, Nat.add_sub_cancel_left]
  exact h

/-- **Corollary 1.4(b)**, moments: `⟨S^{2n}⟩ ≤ (2n-1)!! ⟨S²⟩ⁿ`. -/
theorem moment_bound (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x)
    (n : ℕ) : gibbs J (fun _ _ => 0) (fun s : V → Sph m => Sc c s ^ (2 * n)) ≤
      (Nat.doubleFactorial (2 * n - 1)) * gibbs J (fun _ _ => 0) (fun s : V → Sph m => Sc c s ^ 2) ^ n := by
  obtain ⟨p, hp⟩ := Fl_limit (m := m) J hJ c hc
  have h := hp.moments n
  have e : ∀ k, (iteratedDeriv k (Fl m J c) 0 / Fl m J c 0).re =
      gibbs J (fun _ _ => 0) (fun s : V → Sph m => Sc c s ^ k) := by
    intro k
    have := Fl_moment (m := m) J c k 0
    rw [Complex.ofReal_zero] at this
    rw [this, Complex.ofReal_re, rline_zero]
  rw [e, e] at h
  have h2 : ((2 * n).factorial : ℝ) / (2 ^ n * n.factorial) = Nat.doubleFactorial (2 * n - 1) := by
    cases n with
    | zero => simp
    | succ n =>
      have h3 : (2 * (n + 1)).factorial = (2 ^ (n + 1) * (n + 1).factorial) *
          Nat.doubleFactorial (2 * (n + 1) - 1) := by
        rw [← Nat.doubleFactorial_two_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
          Nat.factorial_eq_mul_doubleFactorial]; rfl
      rw [h3]; push_cast; field_simp
  rwa [h2] at h

end LeeYang
