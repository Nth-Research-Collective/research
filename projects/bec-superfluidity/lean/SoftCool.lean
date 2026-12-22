import SoftUniform
import Mathlib.Analysis.Normed.Group.Tannery

/-! Cooling at fixed volume, for infinitely many particle numbers. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology
open Matrix ChallengeSoft Filter

namespace Bec.Soft

open Cooling

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {b : ℝ}

theorem Sys.at (h : Sys w U 1) (hb : 0 < b) : Sys w U b := ⟨hb, h.hU, h.hw, h.hs, h.hd⟩

/-! ### Spectral sums -/

variable (hard w U v) in
/-- The Hamiltonian in one sector. -/
def Hm (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ := block (ham w U v (fun _ _ => 0) 0) N

theorem Hm_herm (h : Sys w U 1) (N : ℕ) : (Hm hard w U v N).IsHermitian := by
  have h₁ := T0_herm (hard := hard) (v := v) h N
  have e : Hm hard w U v N = -block (T0 w U v 1) N := by
    ext p q
    rw [Matrix.neg_apply, Hm, block, block, T0]
    push_cast
    ring
  rw [e]
  exact h₁.neg

/-- The energy levels of one sector. -/
def En (h : Sys w U 1) (v : X → ℝ) (hard : X → Bool) (N : ℕ) (i : Sector hard N) : ℝ :=
  (Hm_herm (hard := hard) (v := v) h N).eigenvalues i

theorem tr_spec (h : Sys w U 1) (b : ℝ) (N : ℕ) (T : Matrix (Sector hard N) (Sector hard N) ℂ) :
    (trace (eK w U v b hard N * T)).re =
      ∑ i, Real.exp (-b * En h v hard N i) * (eig (Hm_herm (hard := hard) (v := v) h N) T i i).re :=
  trace_spectral (Hm_herm (hard := hard) (v := v) h N) b T

theorem zs_spec (h : Sys w U 1) (b : ℝ) (N : ℕ) :
    zs hard w U v b N = ∑ i, Real.exp (-b * En h v hard N i) := by
  have := tr_spec (hard := hard) (v := v) h b N 1
  rw [Matrix.mul_one] at this
  rw [zs, this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_one, Matrix.one_apply_eq, Complex.one_re, mul_one]

theorem exp_le_zs (h : Sys w U 1) (N : ℕ) (i : Sector hard N) :
    Real.exp (-En h v hard N i) ≤ zs hard w U v 1 N := by
  rw [zs_spec h]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => Real.exp (-1 * En h v hard N i))
    (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i))
  rw [neg_one_mul]

omit [Fintype X] [DecidableEq X] in
/-- Levels that grow without bound have a lowest one, and a gap above it. -/
theorem exists_gap {F : ℕ → Type} [∀ N, Fintype (F N)] (E : ∀ N, F N → ℝ) (i₀ : F 0) (K : ℕ)
    (hhigh : ∀ N, K ≤ N → ∀ i, E 0 i₀ + 1 < E N i) : ∃ E₀ g : ℝ, 0 < g ∧ (∃ N i, E N i = E₀) ∧
      ∀ N i, E N i = E₀ ∨ E₀ + g ≤ E N i := by
  classical
  let S : Finset (Σ N, F N) := (Finset.range (K + 1)).sigma fun _ => Finset.univ
  let f : (Σ N, F N) → ℝ := fun z => E z.1 z.2
  have hF : (⟨0, i₀⟩ : Σ N, F N) ∈ S :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos K), Finset.mem_univ _⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image S f ⟨_, hF⟩
  have hze : f z ≤ E 0 i₀ := hmin _ hF
  have hout (N : ℕ) (i : F N) (hn : (⟨N, i⟩ : Σ N, F N) ∉ S) : f z + 1 ≤ E N i := by
    have hN : K ≤ N := by
      by_contra hlt
      exact hn (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by change N < K + 1; omega),
        Finset.mem_univ _⟩)
    have := hhigh N hN i
    linarith
  by_cases hF' : (S.filter fun y => f y ≠ f z).Nonempty
  · obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image _ f hF'
    obtain ⟨hyF, hyne⟩ := Finset.mem_filter.mp hy
    have hgap : 0 < f y - f z := sub_pos.mpr (lt_of_le_of_ne (hmin y hyF) (Ne.symm hyne))
    refine ⟨f z, min 1 (f y - f z), lt_min one_pos hgap, ⟨z.1, z.2, rfl⟩, fun N i => ?_⟩
    by_cases hi : (⟨N, i⟩ : Σ N, F N) ∈ S
    · by_cases he : f ⟨N, i⟩ = f z
      · exact Or.inl he
      · right
        have := hymin _ (Finset.mem_filter.mpr ⟨hi, he⟩)
        have := min_le_right 1 (f y - f z)
        change _ ≤ f ⟨N, i⟩
        linarith
    · right
      have := hout N i hi
      have := min_le_left 1 (f y - f z)
      linarith
  · refine ⟨f z, 1, one_pos, ⟨z.1, z.2, rfl⟩, fun N i => ?_⟩
    by_cases hi : (⟨N, i⟩ : Σ N, F N) ∈ S
    · left
      by_contra he
      exact hF' ⟨_, Finset.mem_filter.mpr ⟨hi, he⟩⟩
    · exact Or.inr (hout N i hi)

/-- There is a lowest level, and a gap above it. -/
theorem ground (h : Sys w U 1) (v : X → ℝ) (hard : X → Bool) : ∃ E₀ g : ℝ, 0 < g ∧
    (∃ N i, En h v hard N i = E₀) ∧ ∀ N i, En h v hard N i = E₀ ∨ E₀ + g ≤ En h v hard N i := by
  let i₀ : Sector hard 0 := ⟨⟨fun _ => 0, fun _ _ => Nat.zero_le 1⟩, Finset.sum_const_zero⟩
  have ht := (zs_hasSum (hard := hard) (v := v) h).summable.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (ht.eventually_lt_const (Real.exp_pos (-(En h v hard 0 i₀ + 1))))
  refine exists_gap (F := fun N => Sector hard N) (En h v hard) i₀ K fun N hN i => ?_
  have := Real.exp_lt_exp.mp ((exp_le_zs h N i).trans_lt (hK N hN))
  linarith

theorem eig_entry {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (T : Matrix n n ℂ) (i j : n) :
    ‖eig hH T i j‖ ≤ (Fintype.card n : ℝ) ^ 2 * ‖T‖ := by
  set V := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have h₁ : ‖V‖ ≤ Fintype.card n := by
    have := norm_le_card (T := V) zero_le_one fun p q =>
      entry_norm_bound_of_unitary hH.eigenvectorUnitary.2 p q
    rwa [mul_one] at this
  have h₂ : ‖star V‖ ≤ Fintype.card n := by
    have := norm_le_card (T := star V) zero_le_one fun p q => by
      rw [Matrix.star_apply, norm_star]
      exact entry_norm_bound_of_unitary hH.eigenvectorUnitary.2 q p
    rwa [mul_one] at this
  refine (norm_entry_le _ i j).trans ?_
  rw [eig_apply, Unitary.conjStarAlgAut_star_apply]
  calc _ ≤ ‖star V‖ * ‖T‖ * ‖V‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Fintype.card n * ‖T‖ * Fintype.card n := by gcongr
    _ = _ := by ring

theorem zs_decay (h : Sys w U b) : Decay fun N => zs hard w U v b N :=
  ((exp_decay (hard := hard) (v := v) h).mul_EB (card_EB (hard := hard)) fun N => Nat.cast_nonneg _).mono
    fun N => ((Complex.re_le_norm _).trans (SecondVar.norm_trace_le _)).trans (le_of_eq (mul_comm _ _))

/-! ### Diagonal sums -/

variable (hard) in
/-- The thermal sum relative to the energy `E₀`. -/
def Qs (h : Sys w U 1) (v : X → ℝ) (E₀ : ℝ) (T : ∀ N, Matrix (Sector hard N) (Sector hard N) ℂ)
    (b : ℝ) (N : ℕ) : ℝ :=
  ∑ i, Real.exp (-b * (En h v hard N i - E₀)) * (eig (Hm_herm (hard := hard) (v := v) h N) (T N) i i).re

theorem Qs_eq (h : Sys w U 1) (E₀ : ℝ) (T : ∀ N, Matrix (Sector hard N) (Sector hard N) ℂ) (b : ℝ)
    (N : ℕ) : (trace (eK w U v b hard N * T N)).re = Real.exp (-b * E₀) * Qs hard h v E₀ T b N := by
  rw [tr_spec h, Qs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem Qs_tendsto (h : Sys w U 1) {E₀ g : ℝ} (hg : 0 < g)
    (hE : ∀ N i, En h v hard N i = E₀ ∨ E₀ + g ≤ En h v hard N i)
    {T : ∀ N, Matrix (Sector hard N) (Sector hard N) ℂ} (hT : EB fun N => ‖T N‖) :
    ∃ l, Tendsto (fun b => ∑' N, Qs hard h v E₀ T b N) atTop (𝓝 l) := by
  refine ⟨∑' N, ∑ i, (if En h v hard N i = E₀ then 1 else 0) *
    (eig (Hm_herm (hard := hard) (v := v) h N) (T N) i i).re, ?_⟩
  refine tendsto_tsum_of_dominated_convergence (bound := fun N => Real.exp E₀ *
    (zs hard w U v 1 N * ((Fintype.card (Sector hard N) : ℝ) ^ 2 * ‖T N‖))) ?_ (fun N => ?_) ?_
  · refine Summable.mul_left _ (Decay.summable ((zs_decay h).mul_EB ?_ fun N => by positivity)
      fun N => mul_nonneg (zs_nonneg h N) (by positivity))
    have hc := card_EB (hard := hard)
    refine ((hc.mul hc fun N => Nat.cast_nonneg _).mul hT fun N => norm_nonneg _).mono fun N => ?_
    rw [pow_two]
  · refine tendsto_finset_sum _ fun i _ => Tendsto.mul_const _ ?_
    rcases hE N i with e | e
    · simp [e]
    · have hΔ : 0 < En h v hard N i - E₀ := by linarith
      rw [if_neg (by linarith)]
      have h₁ : Tendsto (fun b : ℝ => -(b * (En h v hard N i - E₀))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hΔ)
      refine (Real.tendsto_exp_atBot.comp h₁).congr fun b => ?_
      simp [Function.comp]
  · filter_upwards [eventually_ge_atTop 1] with b hb N
    rw [Real.norm_eq_abs, Qs, zs_spec h, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) ((Complex.abs_re_le_norm _).trans (eig_entry _ _ _ _))
      (abs_nonneg _) (Real.exp_pos _).le
    have : 0 ≤ En h v hard N i - E₀ := by rcases hE N i with e | e <;> linarith
    nlinarith

theorem one_EB : EB fun N => ‖(1 : Matrix (Sector hard N) (Sector hard N) ℂ)‖ :=
  (EB.const 1).mono fun N => by
    rcases isEmpty_or_nonempty (Sector hard N) with h | h
    · rw [Subsingleton.elim (1 : Matrix (Sector hard N) (Sector hard N) ℂ) 0, norm_zero]
      exact zero_le_one
    · rw [norm_one]

/-- The partition trace relative to the lowest level. -/
def Ds (h : Sys w U 1) (v : X → ℝ) (hard : X → Bool) (E₀ b : ℝ) : ℝ :=
  ∑' N, Qs hard h v E₀ (fun _ => 1) b N

theorem Zp_Ds (h : Sys w U 1) (E₀ : ℝ) (hb : 0 < b) :
    Zp hard w U v b = Real.exp (-b * E₀) * Ds h v hard E₀ b := by
  rw [Ds, ← tsum_mul_left, ← (zs_hasSum (h.at hb)).tsum_eq]
  refine tsum_congr fun N => ?_
  rw [← Qs_eq h E₀ (fun _ => 1), Matrix.mul_one, zs]

theorem Ds_ge (h : Sys w U 1) {E₀ : ℝ} (hE : ∃ N i, En h v hard N i = E₀) (hb : 0 < b) :
    1 ≤ Ds h v hard E₀ b := by
  obtain ⟨N, i, e⟩ := hE
  have hz := (zs_hasSum (hard := hard) (v := v) (h.at hb)).mul_left (Real.exp (b * E₀))
  have hs : Summable fun N => Qs hard h v E₀ (fun _ => 1) b N := by
    refine hz.summable.congr fun N => ?_
    have := Qs_eq (hard := hard) (v := v) h E₀ (fun _ => 1) b N
    rw [Matrix.mul_one] at this
    rw [zs, this, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  have hq (N : ℕ) : Qs hard h v E₀ (fun _ => 1) b N = ∑ i, Real.exp (-b * (En h v hard N i - E₀)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [map_one, Matrix.one_apply_eq, Complex.one_re, mul_one]
  have h₀ (N : ℕ) : 0 ≤ Qs hard h v E₀ (fun _ => 1) b N := by
    rw [hq]
    exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  refine le_trans ?_ (hs.le_tsum N fun M _ => h₀ M)
  rw [hq]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun i => Real.exp (-b * (En h v hard N i - E₀))) (fun i _ => (Real.exp_pos _).le)
    (Finset.mem_univ i))
  simp only [e, sub_self, mul_zero, Real.exp_zero]

/-- Correlations converge on cooling. -/
theorem corr_cool (h : Sys w U 1) (x y : X) :
    ∃ l, Tendsto (fun b => corr hard w U v b x y) atTop (𝓝 l) := by
  obtain ⟨E₀, g, hg, hex, hE⟩ := ground h v hard
  obtain ⟨l, hl⟩ := Qs_tendsto (hard := hard) (v := v) h hg hE (T := fun N => block (hop x y) N)
    (mild_hop x y).block
  obtain ⟨D, hD⟩ := Qs_tendsto (hard := hard) (v := v) h hg hE (T := fun _ => 1) one_EB
  have hD₁ : 1 ≤ D := ge_of_tendsto hD (by
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact Ds_ge h hex hb)
  refine ⟨l / D, (hl.div hD (by linarith)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with b hb
  have h₁ := (gs_hasSum (hard := hard) (v := v) (h.at hb) x y).tsum_eq
  have h₂ : ∑' N, gs hard w U v b x y N =
      Real.exp (-b * E₀) * ∑' N, Qs hard h v E₀ (fun N => block (hop x y) N) b N := by
    rw [← tsum_mul_left]
    exact tsum_congr fun N => Qs_eq h E₀ (fun N => block (hop x y) N) b N
  have hz := Zp_pos (hard := hard) (v := v) (h.at hb)
  have hD₀ : 0 < Ds h v hard E₀ b := lt_of_lt_of_le one_pos (Ds_ge h hex hb)
  rw [h₂, Zp_Ds h E₀ hb, mul_assoc] at h₁
  have h₃ := mul_left_cancel₀ (Real.exp_pos _).ne' h₁
  change (∑' N, Qs hard h v E₀ (fun N => block (hop x y) N) b N) / Ds h v hard E₀ b = _
  rw [h₃, mul_div_cancel_left₀ _ hD₀.ne']

/-- The free energy per unit temperature converges to the lowest level. -/
theorem logZ_cool (h : Sys w U 1) {E₀ g : ℝ} (hg : 0 < g) (hex : ∃ N i, En h v hard N i = E₀)
    (hE : ∀ N i, En h v hard N i = E₀ ∨ E₀ + g ≤ En h v hard N i) :
    Tendsto (fun b => Real.log (Zp hard w U v b) / b) atTop (𝓝 (-E₀)) := by
  obtain ⟨D, hD⟩ := Qs_tendsto (hard := hard) (v := v) h hg hE (T := fun _ => 1) one_EB
  have hD₁ : 1 ≤ D := ge_of_tendsto hD (by
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact Ds_ge h hex hb)
  have h₁ : Tendsto (fun b => -E₀ + Real.log (Ds h v hard E₀ b) / b) atTop (𝓝 (-E₀ + 0)) :=
    tendsto_const_nhds.add ((hD.log (by linarith)).div_atTop tendsto_id)
  rw [add_zero] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hD₀ : 0 < Ds h v hard E₀ b := lt_of_lt_of_le one_pos (Ds_ge h hex hb)
  rw [Zp_Ds h E₀ hb, Real.log_mul (Real.exp_pos _).ne' hD₀.ne', Real.log_exp]
  field_simp

/-! ### The curvature -/

theorem dd_shift (x y s : ℝ) : dd (x + s) (y + s) = Real.exp s * dd x y := by
  unfold dd
  simp only [add_left_inj, Real.exp_add]
  split_ifs
  · ring
  · rw [add_sub_add_right_eq_sub]; ring

/-- The scaled kernel away from pairs of lowest levels. -/
theorem dd_bound {g b x y : ℝ} (hg : 0 < g) (hb : 1 ≤ b) (hx : x = 0 ∨ g ≤ x) (hy : y = 0 ∨ g ≤ y)
    (hxy : ¬(x = 0 ∧ y = 0)) :
    |b * dd (-b * x) (-b * y)| ≤ (1 + 1 / g) * (Real.exp (-x) + Real.exp (-y)) := by
  have hb₀ : 0 < b := by linarith
  -- a bound for one decaying factor
  have key {m : ℝ} (hm : g ≤ m) : b * Real.exp (-b * m) ≤ (1 + 1 / g) * Real.exp (-m) := by
    have h₁ : Real.exp (-b * m) = Real.exp (-((b - 1) * m)) * Real.exp (-m) := by
      rw [← Real.exp_add]; congr 1; ring
    have h₂ : b * Real.exp (-((b - 1) * m)) ≤ 1 + 1 / g := by
      have h₃ := Real.add_one_le_exp ((b - 1) * m)
      have h₄ : (b - 1) * g ≤ (b - 1) * m := mul_le_mul_of_nonneg_left hm (by linarith)
      have h₅ : b ≤ (1 + 1 / g) * Real.exp ((b - 1) * m) := by
        have h₆ : (1 + 1 / g) * ((b - 1) * g + 1) ≤ (1 + 1 / g) * Real.exp ((b - 1) * m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h₇ : (1 + 1 / g) * ((b - 1) * g + 1) = b + ((b - 1) * g + 1 / g) := by field_simp; ring
        have : 0 ≤ (b - 1) * g + 1 / g :=
          add_nonneg (mul_nonneg (by linarith) hg.le) (by positivity)
        linarith
      calc _ ≤ (1 + 1 / g) * Real.exp ((b - 1) * m) * Real.exp (-((b - 1) * m)) :=
            mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h₁, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  -- the divided difference is at most the larger exponential
  have hdd {x y : ℝ} (hle : x ≤ y) (hne : x ≠ y) : |b * dd (-b * x) (-b * y)| =
      (Real.exp (-b * x) - Real.exp (-b * y)) / (y - x) := by
    have h₀ : -b * x ≠ -b * y := fun e => hne (mul_left_cancel₀ (neg_ne_zero.mpr hb₀.ne') e)
    have hd : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne hle hne)
    have hm : Real.exp (-b * y) ≤ Real.exp (-b * x) := Real.exp_le_exp.mpr (by nlinarith)
    rw [dd, if_neg h₀]
    have e : b * ((Real.exp (-b * x) - Real.exp (-b * y)) / (-b * x - -b * y)) =
        (Real.exp (-b * x) - Real.exp (-b * y)) / (y - x) := by
      rw [show -b * x - -b * y = b * (y - x) by ring]
      field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hd.le)]
  have hone {x y : ℝ} (hle : x ≤ y) (hne : x ≠ y) (hx : 0 ≤ x) :
      (Real.exp (-b * x) - Real.exp (-b * y)) / (y - x) ≤ b * Real.exp (-b * x) := by
    have hd : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne hle hne)
    rw [div_le_iff₀ hd]
    have h₁ := Real.add_one_le_exp (-(b * (y - x)))
    have h₂ : Real.exp (-b * y) = Real.exp (-b * x) * Real.exp (-(b * (y - x))) := by
      rw [← Real.exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-b * x)).le
    rw [h₂]
    linarith
  -- the ordered case
  have hord {x y : ℝ} (hx : x = 0 ∨ g ≤ x) (hy : y = 0 ∨ g ≤ y) (hxy : ¬(x = 0 ∧ y = 0))
      (hle : x ≤ y) : |b * dd (-b * x) (-b * y)| ≤ (1 + 1 / g) * (Real.exp (-x) + Real.exp (-y)) := by
    have hc : 0 < 1 + 1 / g := by positivity
    have hy₀ := Real.exp_pos (-y)
    have hsum : (1 + 1 / g) * Real.exp (-x) ≤ (1 + 1 / g) * (Real.exp (-x) + Real.exp (-y)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    refine le_trans ?_ hsum
    by_cases hne : x = y
    · have hgx : g ≤ x := by
        rcases hx with e | e
        · exact absurd ⟨e, hne ▸ e⟩ hxy
        · exact e
      rw [hne, dd, if_pos rfl, abs_of_nonneg (by positivity), ← hne]
      exact key hgx
    · rw [hdd hle hne]
      rcases hx with e | e
      · have hgy : g ≤ y := by
          rcases hy with e' | e'
          · exact absurd ⟨e, e'⟩ hxy
          · exact e'
        subst e
        rw [mul_zero, Real.exp_zero, sub_zero, neg_zero, Real.exp_zero, mul_one]
        have h₁ : (1 - Real.exp (-b * y)) / y ≤ 1 / g :=
          div_le_div₀ zero_le_one (by linarith [Real.exp_pos (-b * y)]) hg hgy
        linarith
      · exact (hone hle hne (hg.le.trans e)).trans (key e)
  rcases le_total x y with hle | hle
  · exact hord hx hy hxy hle
  · have hs : dd (-b * x) (-b * y) = dd (-b * y) (-b * x) := by
      unfold dd
      by_cases e : -b * x = -b * y
      · rw [if_pos e, if_pos e.symm, e]
      · rw [if_neg e, if_neg (Ne.symm e), ← neg_sub (Real.exp (-b * y)), ← neg_sub (-b * y), neg_div_neg_eq]
    rw [hs, add_comm (Real.exp (-x))]
    exact hord hy hx (fun e => hxy ⟨e.2, e.1⟩) hle

/-- The scaled kernel converges away from pairs of lowest levels. -/
theorem dd_tendsto {g x y : ℝ} (hg : 0 < g) (hx : x = 0 ∨ g ≤ x) (hy : y = 0 ∨ g ≤ y)
    (hxy : ¬(x = 0 ∧ y = 0)) : ∃ l, Tendsto (fun b => b * dd (-b * x) (-b * y)) atTop (𝓝 l) := by
  have hexp {m : ℝ} (hm : m = 0 ∨ g ≤ m) :
      Tendsto (fun b : ℝ => Real.exp (-b * m)) atTop (𝓝 (if m = 0 then 1 else 0)) := by
    rcases hm with e | e
    · simp [e]
    · rw [if_neg (by linarith)]
      have h₁ : Tendsto (fun b : ℝ => -(b * m)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (by linarith))
      refine (Real.tendsto_exp_atBot.comp h₁).congr fun b => ?_
      simp [Function.comp]
  by_cases hne : x = y
  · have hgx : g ≤ x := by
      rcases hx with e | e
      · exact absurd ⟨e, hne ▸ e⟩ hxy
      · exact e
    refine ⟨0, ?_⟩
    have h₁ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h₂ : Tendsto (fun b : ℝ => b * x) atTop atTop := tendsto_id.atTop_mul_const (by linarith)
    have h₃ := (h₁.comp h₂).const_mul x⁻¹
    rw [mul_zero] at h₃
    refine h₃.congr fun b => ?_
    have hx₀ : x ≠ 0 := by linarith
    rw [← hne, dd, if_pos rfl]
    simp only [Function.comp, pow_one, neg_mul]
    field_simp
  · refine ⟨_, (((hexp hx).sub (hexp hy)).div_const (y - x)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with b hb
    have h₀ : -b * x ≠ -b * y := fun e => hne (mul_left_cancel₀ (neg_ne_zero.mpr hb.ne') e)
    have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [dd, if_neg h₀, show -b * x - -b * y = b * (y - x) by ring]
    field_simp

end Bec.Soft

#print axioms Bec.Soft.corr_cool
#print axioms Bec.Soft.logZ_cool
#print axioms Bec.Soft.dd_bound
