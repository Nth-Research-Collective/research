import SoftGreen
import ChallengeLimit

/-! The quantities of Theorem 2 at one volume, as limits of quantities at finite temperature. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology ENNReal
open Matrix ChallengeSoft ChallengeLimit Filter

namespace Bec.Soft

open Challenge (Torus torusWeights torusPhase normSq direction profile)

open Classical in
/-- The repulsion used at finite temperature. Its value on hard-core sites has no effect. -/
def ue (U : ℝ≥0∞) : ℝ := if U = ∞ then 1 else U.toReal

open Classical in
def hcf (U : ℝ≥0∞) : Bool := decide (U = ∞)

open Classical in
/-- The temperatures over which the value at `β` is a limit. -/
def Bf (β : ℝ≥0∞) : Filter ℝ := if β = ∞ then atTop else pure β.toReal

variable {d L : ℕ} {t μ : ℝ} {U β : ℝ≥0∞}

theorem ue_pos (hU : 0 < U) : 0 < ue U := by
  unfold ue
  split_ifs with h
  · exact one_pos
  · exact ENNReal.toReal_pos hU.ne' h

theorem ue_top : ue ∞ = 1 := if_pos rfl
theorem ue_fin {U : ℝ≥0∞} (h : U ≠ ∞) : ue U = U.toReal := if_neg h

instance : (Bf β).NeBot := by
  unfold Bf
  split_ifs <;> infer_instance

theorem Bf_ge (hβ : 0 < β) : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ᶠ b in Bf β, b₁ ≤ b := by
  unfold Bf
  split_ifs with h
  · exact ⟨1, one_pos, eventually_ge_atTop 1⟩
  · exact ⟨β.toReal, ENNReal.toReal_pos hβ.ne' h, eventually_pure.mpr le_rfl⟩

theorem Bf_pos (hβ : 0 < β) : ∀ᶠ b in Bf β, 0 < b := by
  obtain ⟨b₁, h₁, h⟩ := Bf_ge hβ
  exact h.mono fun b hb => h₁.trans_le hb

theorem thermal_tendsto (β : ℝ≥0∞) {f : ℝ → ℝ} (h : ∃ l, Tendsto f atTop (𝓝 l)) :
    Tendsto f (Bf β) (𝓝 (thermal β f)) := by
  unfold Bf thermal
  split_ifs with hb
  · exact tendsto_nhds_limUnder h
  · exact tendsto_pure_nhds f _

/-! ### The same quantities with finite repulsion -/

theorem gibbsCorr_eq (t : ℝ) (U : ℝ≥0∞) (μ b : ℝ) (x y : Torus d L) : gibbsCorr t U μ b x y =
    corr (hf d L (hcf U)) (torusWeights t) (fun _ => ue U) (fun _ => -μ) b x y := by
  by_cases h : U = ∞
  · subst h
    have e₁ : hardAt d L ∞ = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₂ : hf d L (hcf ∞) = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₃ : ue ∞ = 1 := ue_top
    rw [gibbsCorr, e₁, e₂, e₃, ENNReal.toReal_top]
    exact corr_one _ _ _ _ _
  · rw [ue_fin h]
    rfl

theorem response_eq (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (a : Torus d L → ℝ) (b : ℝ) :
    response t U μ a b = Rs (hcf U) t (ue U) μ b a := by
  by_cases h : U = ∞
  · subst h
    have e₁ : hardAt d L ∞ = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₂ : hf d L (hcf ∞) = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₃ : ue ∞ = 1 := ue_top
    rw [response, Rs, e₁, e₂, e₃, ENNReal.toReal_top, curvature_one]
  · rw [ue_fin h]
    rfl

theorem partition_eq' (t : ℝ) (U : ℝ≥0∞) (μ b : ℝ) :
    partition (hardAt d L U) (torusWeights t) (fun _ => U.toReal) (fun _ => -μ) (fun _ _ => 0) b 0 =
      Zt (hcf U) t (ue U) μ b d L := by
  by_cases h : U = ∞
  · subst h
    have e₁ : hardAt d L ∞ = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₂ : hf d L (hcf ∞) = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₃ : ue ∞ = 1 := ue_top
    rw [Zt, Zp, e₁, e₂, e₃, ENNReal.toReal_top]
    exact partition_one _ _ _ _ _
  · rw [ue_fin h]
    rfl

theorem levels_eq (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) : levels d L t U μ =
    {E : ℝ | ∃ N, (E : ℂ) ∈ spectrum ℂ
      (Hm (hf d L (hcf U)) (torusWeights t) (fun _ => ue U) (fun _ => -μ) N)} := by
  by_cases h : U = ∞
  · subst h
    have e₁ : hardAt d L ∞ = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₂ : hf d L (hcf ∞) = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₃ : ue ∞ = 1 := ue_top
    unfold levels Hm
    rw [e₁, e₂, e₃, ENNReal.toReal_top, ham_one]
  · rw [ue_fin h]
    rfl

theorem wellPosed_torus (ht : 0 < t) (hU : 0 < U) {b : ℝ} (hb : 0 < b) (a : Torus d L → ℝ) :
    WellPosed (hardAt d L U) (torusWeights t) (fun _ => U.toReal) (fun _ => -μ) b (torusPhase a) 0 := by
  have h := wellPosed (hard := hf d L (hcf U)) (v := fun _ => -μ) (a := torusPhase a) (j := 0)
    (torus_sys (d := d) (L := L) ht (ue_pos hU) hb) (TorusGeom.connected ht) (TorusFlow.phase_antisymm a)
  by_cases hi : U = ∞
  · subst hi
    have e₁ : hardAt d L ∞ = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₂ : hf d L (hcf ∞) = fun _ => true := funext fun _ => decide_eq_true rfl
    have e₃ : ue ∞ = 1 := ue_top
    rw [e₂, e₃] at h
    rw [e₁, ENNReal.toReal_top]
    exact wellPosed_one _ _ _ _ _ h
  · rw [ue_fin hi] at h
    exact h

/-! ### Limits at one volume -/

theorem gibbs_cool (ht : 0 < t) (hU : 0 < U) (x y : Torus d L) :
    ∃ g, Tendsto (fun b => gibbsCorr t U μ b x y) atTop (𝓝 g) := by
  obtain ⟨l, hl⟩ := corr_cool (hard := hf d L (hcf U)) (v := fun _ => -μ)
    (torus_sys ht (ue_pos hU) one_pos) x y
  exact ⟨l, hl.congr fun b => (gibbsCorr_eq t U μ b x y).symm⟩

theorem response_cool (ht : 0 < t) (hU : 0 < U) (a : Torus d L → ℝ) :
    ∃ s, Tendsto (response t U μ a) atTop (𝓝 s) := by
  obtain ⟨l, hl⟩ := curvature_cool (hard := hf d L (hcf U)) (v := fun _ => -μ) (a := torusPhase a)
    (torus_sys ht (ue_pos hU) one_pos) (TorusFlow.phase_antisymm a)
  exact ⟨l / (2 * t * normSq a),
    (hl.div_const _).congr fun b => (response_eq t U μ a b).symm⟩

theorem green_tendsto (ht : 0 < t) (hU : 0 < U) (r : Torus d L) :
    Tendsto (fun b => Gs (hcf U) t (ue U) μ b r) (Bf β) (𝓝 (green t U μ β r)) :=
  (thermal_tendsto β (gibbs_cool ht hU 0 r)).congr fun b => gibbsCorr_eq t U μ b 0 r

theorem stiffness_tendsto (ht : 0 < t) (hU : 0 < U) (a : Torus d L → ℝ) :
    Tendsto (fun b => Rs (hcf U) t (ue U) μ b a) (Bf β) (𝓝 (stiffness t U μ β a)) :=
  (thermal_tendsto β (response_cool ht hU a)).congr fun b => response_eq t U μ a b

/-- The lowest level, and its role as the limit of the free energy. -/
theorem lowest (ht : 0 < t) (hU : 0 < U) : ∃ E₀, IsLeast (levels d L t U μ) E₀ ∧
    Tendsto (fun b => Real.log (Zt (hcf U) t (ue U) μ b d L) / b) atTop (𝓝 (-E₀)) := by
  have h := torus_sys (d := d) (L := L) ht (ue_pos hU) one_pos
  obtain ⟨E₀, g, hg, hex, hE⟩ := ground h (fun _ => -μ) (hf d L (hcf U))
  have hs (N : ℕ) (E : ℝ) : (E : ℂ) ∈ spectrum ℂ
      (Hm (hf d L (hcf U)) (torusWeights t) (fun _ => ue U) (fun _ => -μ) N) ↔
      ∃ i, En h (fun _ => -μ) (hf d L (hcf U)) N i = E := by
    rw [(Hm_herm (hard := hf d L (hcf U)) (v := fun _ => -μ) h N).spectrum_eq_image_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, he⟩
      exact ⟨i, Complex.ofReal_injective he⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨E₀, ⟨?_, ?_⟩, logZ_cool h hg hex hE⟩
  · rw [levels_eq]
    obtain ⟨N, i, e⟩ := hex
    exact ⟨N, (hs N E₀).mpr ⟨i, e⟩⟩
  · rw [levels_eq]
    rintro E ⟨N, hN⟩
    obtain ⟨i, rfl⟩ := (hs N E).mp hN
    rcases hE N i with e | e <;> linarith

theorem pressure_tendsto (ht : 0 < t) (hU : 0 < U) :
    Tendsto (fun b => Real.log (Zt (hcf U) t (ue U) μ b d L) / (b * vol (Torus d L))) (Bf β)
      (𝓝 (pressure d L t U β μ)) := by
  unfold Bf pressure
  split_ifs with hb
  · obtain ⟨E₀, h₁, h₂⟩ := lowest (d := d) (L := L) (μ := μ) ht hU
    rw [h₁.csInf_eq]
    exact (h₂.div_const (volume d L)).congr fun b => div_div _ _ _
  · rw [partition_eq']
    exact tendsto_pure_nhds (fun b => Real.log (Zt (hcf U) t (ue U) μ b d L) / (b * vol (Torus d L))) _

theorem defined (ht : 0 < t) (hU : 0 < U) : Defined d L t U μ := by
  refine ⟨fun b a hb => wellPosed_torus ht hU hb a, gibbs_cool ht hU, response_cool ht hU,
    fun b x r hb => ?_, ?_⟩
  · rw [gibbsCorr_eq, gibbsCorr_eq]
    have h := torus_sys (d := d) (L := L) ht (ue_pos hU) hb
    have hm := torus_hom (d := d) (L := L) (hc := hcf U) t (ue U) μ
    rw [corr_gr hm h, corr_gr hm h, add_sub_cancel_left, sub_zero]
  · obtain ⟨E₀, h₁, _⟩ := lowest (d := d) (L := L) (μ := μ) ht hU
    rw [h₁.csInf_eq]
    exact h₁

/-! ### Properties that pass to the limit -/

theorem green_pos (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) :
    TorusFourier.Pos (green (d := d) (L := L) t U μ β) :=
  TorusFourier.Pos.limit (fun r => green_tendsto (β := β) ht hU r)
    ((Bf_pos hβ).mono fun _ hb => Gs_pos ht (ue_pos hU) hb)

theorem mode_eq (q : Torus d L) : mode t U μ β q = TorusFourier.md (green t U μ β) q := by
  unfold mode TorusFourier.md
  simp only [TorusFourier.chi_exp]
  rfl

theorem condensate_eq : condensate d L t U μ β = TorusFourier.md (green (d := d) (L := L) t U μ β) 0 := by
  rw [TorusFourier.md_zero]
  rfl

theorem pressure_subgrad (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (δ : ℝ) :
    pressure d L t U β μ + δ * green (d := d) (L := L) t U μ β 0 ≤ pressure d L t U β (μ + δ) := by
  have h₁ := (pressure_tendsto (d := d) (L := L) (μ := μ) (β := β) ht hU).add
    ((green_tendsto (μ := μ) (β := β) ht hU (0 : Torus d L)).const_mul δ)
  refine le_of_tendsto_of_tendsto h₁ (pressure_tendsto (d := d) (L := L) (μ := μ + δ) (β := β) ht hU) ?_
  filter_upwards [Bf_pos hβ] with b hb
  have h := logZ_subgrad (d := d) (L := L) (hc := hcf U) (μ := μ) ht (ue_pos hU) hb δ
  have hV := vol_pos (X := Torus d L)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  field_simp

theorem pressure_nonneg (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) : 0 ≤ pressure d L t U β μ := by
  refine ge_of_tendsto (pressure_tendsto (d := d) (L := L) (μ := μ) (β := β) ht hU) ?_
  filter_upwards [Bf_pos hβ] with b hb
  have hV := vol_pos (X := Torus d L)
  exact div_nonneg (logZ_nonneg ht (ue_pos hU) hb) (by positivity)

theorem pressure_le (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) (d : ℕ) (μ : ℝ) :
    ∃ C, ∀ L, pressure d L t U β μ ≤ C := by
  obtain ⟨b₁, h₁, h⟩ := Bf_ge hβ
  refine ⟨pc d t (ue U) μ b₁, fun L => ?_⟩
  refine le_of_tendsto (pressure_tendsto (d := d) (L := L) (μ := μ) (β := β) ht hU) ?_
  filter_upwards [h] with b hb
  have hb₀ := h₁.trans_le hb
  have hV := vol_pos (X := Torus d L)
  rw [div_le_iff₀ (by positivity)]
  refine (logZ_le ht (ue_pos hU) h₁ hb).trans (le_of_eq ?_)
  ring

/-- A strict pressure bound gives the cut at the temperatures that approach `β`. -/
theorem cut_eventually (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {δ r' : ℝ}
    (h : pressure d L t U β (μ + δ) - pressure d L t U β μ < δ * r') :
    ∀ᶠ b in Bf β, Zt (hcf U) t (ue U) (μ + δ) b d L ≤
      Real.exp (b * δ * r' * vol (Torus d L)) * Zt (hcf U) t (ue U) μ b d L := by
  have h₁ := (pressure_tendsto (d := d) (L := L) (μ := μ + δ) (β := β) ht hU).sub
    (pressure_tendsto (d := d) (L := L) (μ := μ) (β := β) ht hU)
  filter_upwards [h₁.eventually_lt_const h, Bf_pos hβ] with b h₂ hb
  have hV := vol_pos (X := Torus d L)
  have hz := Zp_pos (hard := hf d L (hcf U)) (v := fun _ => -μ) (torus_sys ht (ue_pos hU) hb)
  have hz' := Zp_pos (hard := hf d L (hcf U)) (v := fun _ => -(μ + δ)) (torus_sys ht (ue_pos hU) hb)
  change 0 < Zt (hcf U) t (ue U) μ b d L at hz
  change 0 < Zt (hcf U) t (ue U) (μ + δ) b d L at hz'
  rw [← sub_div, div_lt_iff₀ (by positivity)] at h₂
  rw [← Real.log_le_log_iff hz' (mul_pos (Real.exp_pos _) hz),
    Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]
  linarith

end Bec.Soft

#print axioms Bec.Soft.defined
#print axioms Bec.Soft.pressure_subgrad
#print axioms Bec.Soft.cut_eventually
