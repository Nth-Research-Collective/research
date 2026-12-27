import C01.Reflexive
set_option linter.all false

/-! # No equivalent norm on `E` has a countable boundary; Lemma 9 -/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

/-- The truncation as an operator on `E`. -/
def truncE (J : Finset ℕ+) (x : E 𝕜) : E 𝕜 := ⟨trunc 𝕜 J (x : C(Omega, 𝕜)), trunc_mem J x.2⟩

lemma truncE_eq (J : Finset ℕ+) (x : E 𝕜) : truncE J x = ∑ i ∈ J, (Ebasis 𝕜).coord i x • Ebasis 𝕜 i := by
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]; exact trunc_eq_sum _ x.2

lemma norm_truncE_le (J : Finset ℕ+) (x : E 𝕜) : ‖truncE J x‖ ≤ ‖x‖ := norm_trunc_le J _

lemma coord_basis (i j : ℕ+) : (Ebasis 𝕜).coord i (Ebasis 𝕜 j) = if i = j then 1 else 0 := by
  rw [(Ebasis 𝕜).ortho i j]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma coord_truncE (J : Finset ℕ+) (x : E 𝕜) (i : ℕ+) :
    (Ebasis 𝕜).coord i (truncE J x) = if i ∈ J then (Ebasis 𝕜).coord i x else 0 := by
  rw [truncE_eq, map_sum]
  simp [coord_basis]

section Boundary

variable (p : Seminorm 𝕜 (E 𝕜)) {c C : ℝ} (hc : 0 < c) (h1 : ∀ x, c * ‖x‖ ≤ p x) (h2 : ∀ x, p x ≤ C * ‖x‖)
  (f : ℕ → StrongDual 𝕜 (E 𝕜)) (hf : ∀ n x, ‖f n x‖ ≤ p x)
include hc h1

lemma step_vector (n : ℕ) (N : ℕ+) : ∃ (N' : ℕ+) (w : E 𝕜), N < N' ∧ 0 < p w ∧ (∀ i ≤ n, f i w = 0) ∧
    (∀ i ≤ N, (Ebasis 𝕜).coord i w = 0) ∧ truncE (Finset.Iic N') w = w := by
  classical
  let e : Fin (n + 2) → ℕ+ := fun j => N + ⟨j + 1, Nat.succ_pos _⟩
  have he : Function.Injective e := fun a b h => by
    have := congrArg PNat.val (add_left_cancel h); simpa [Fin.ext_iff] using this
  let L : (Fin (n + 2) → 𝕜) →ₗ[𝕜] E 𝕜 := Fintype.linearCombination 𝕜 fun j => Ebasis 𝕜 (e j)
  have hL : ∀ b, L b = ∑ j, b j • Ebasis 𝕜 (e j) := fun b => Fintype.linearCombination_apply _ _ _
  let T : (Fin (n + 2) → 𝕜) →ₗ[𝕜] (Fin (n + 1) → 𝕜) := LinearMap.pi fun i => (f i).toLinearMap ∘ₗ L
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simp))
  have hcoord : ∀ i, (Ebasis 𝕜).coord i (L b) = ∑ j, if i = e j then b j else 0 := by
    intro i; rw [hL, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, coord_basis]; simp
  have hw : L b ≠ 0 := by
    intro h0
    refine hb0 (funext fun j => ?_)
    have h3 := hcoord (e j)
    rw [h0, map_zero, Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk (he h).symm) (by simp)] at h3
    simpa using h3.symm
  refine ⟨N + ⟨n + 2, Nat.succ_pos _⟩, L b, PNat.lt_add_right _ _, ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · exact (mul_pos hc (norm_pos_iff.2 hw)).trans_le (h1 _)
  · exact congrFun (LinearMap.mem_ker.1 hb) ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [hcoord]
    refine Finset.sum_eq_zero fun j _ => if_neg ?_
    rintro rfl; exact absurd hi (not_le.2 (PNat.lt_add_right _ _))
  · rw [truncE_eq, hL]
    simp only [← hL, hcoord]
    have h4 : ∀ j, e j ∈ Finset.Iic (N + ⟨n + 2, Nat.succ_pos _⟩ : ℕ+) := fun j => by
      rw [Finset.mem_Iic]
      exact Nat.add_le_add_left (by have := j.2; omega : (j : ℕ) + 1 ≤ n + 2) (N : ℕ)
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ite_smul, h4 j]

include h2 in
lemma continuous_p : Continuous p := by
  have hC : LipschitzWith (Real.toNNReal C) p := LipschitzWith.of_dist_le_mul fun x y => by
    have hC0 : 0 ≤ C ∨ ‖x - y‖ = 0 := by
      by_cases h : ‖x - y‖ = 0
      · exact Or.inr h
      · left
        have h3 := (h1 (x - y)).trans (h2 (x - y))
        have h4 : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
        exact hc.le.trans (le_of_mul_le_mul_right h3 h4)
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_sub_map_le_sub p x y).trans ((h2 _).trans ?_)
    rcases hC0 with h | h
    · rw [Real.coe_toNNReal _ h]
    · rw [h]; simp
  exact hC.continuous

/-- The state of the construction. -/
def Inv (n : ℕ) (N : ℕ+) (x : E 𝕜) : Prop := p x = 1 - (1 / 2) ^ n ∧ truncE (Finset.Iic N) x = x ∧ n < N

include h2 in
lemma step_state (n : ℕ) (N : ℕ+) (x : E 𝕜) (hx : Inv p n N x) : ∃ (N' : ℕ+) (x' : E 𝕜), Inv p (n + 1) N' x' ∧ N ≤ N' ∧
    (∀ i ≤ n, f i x' = f i x) ∧ ∀ i ≤ N, (Ebasis 𝕜).coord i x' = (Ebasis 𝕜).coord i x := by
  obtain ⟨N', w, hN, hw, hfw, hcw, htw⟩ := step_vector p hc h1 f n N
  have hcont0 : Continuous fun r : ℝ => (r : 𝕜) • w :=
    (RCLike.continuous_ofReal (K := 𝕜)).smul (continuous_const (y := w))
  have hcont : Continuous fun r : ℝ => p (x + (r : 𝕜) • w) :=
    (continuous_p p hc h1 h2).comp (continuous_const.add hcont0)
  have h0 : p (x + ((0 : ℝ) : 𝕜) • w) ≤ 1 - (1 / 2) ^ (n + 1) := by
    simp only [RCLike.ofReal_zero, zero_smul, add_zero]
    rw [hx.1, pow_succ]
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  have hR : 1 - (1 / 2) ^ (n + 1) ≤ p (x + ((2 / p w : ℝ) : 𝕜) • w) := by
    have h3 : p (((2 / p w : ℝ) : 𝕜) • w) = 2 := by
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]; field_simp
    have h4 : p (((2 / p w : ℝ) : 𝕜) • w) ≤ p (x + ((2 / p w : ℝ) : 𝕜) • w) + p x := by
      have := map_sub_le_add p (x + ((2 / p w : ℝ) : 𝕜) • w) x
      rwa [add_sub_cancel_left] at this
    have h5 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have h6 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    rw [h3, hx.1] at h4; linarith
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 / p w) hcont.continuousOn ⟨h0, hR⟩
  refine ⟨N', x + (r : 𝕜) • w, ⟨hr, ?_, ?_⟩, hN.le, fun i hi => ?_, fun i hi => ?_⟩
  · have h3 : truncE (Finset.Iic N') x = x := by
      conv_lhs => rw [← hx.2.1]
      rw [truncE_eq]
      conv_rhs => rw [← hx.2.1, truncE_eq]
      simp only [coord_truncE, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem]
      congr 1; ext i; simp only [Finset.mem_inter, Finset.mem_Iic]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hN.le, h⟩⟩
    have h4 : truncE (Finset.Iic N') (x + (r : 𝕜) • w) = truncE (Finset.Iic N') x + (r : 𝕜) • truncE (Finset.Iic N') w :=
      Subtype.ext (by simp [truncE])
    rw [h4, h3, htw]
  · have h3 := hx.2.2
    have h4 : (N : ℕ) < N' := hN
    omega
  · rw [map_add, map_smul, hfw i hi, smul_zero, add_zero]
  · rw [map_add, map_smul, hcw i hi, smul_zero, add_zero]

include h2 hf in
/-- There is a vector that attains its norm at no functional of the sequence. -/
theorem exists_not_attained : ∃ x : E 𝕜, p x = 1 ∧ ∀ n, ‖f n x‖ < p x := by
  classical
  let St : Type := {s : ℕ × ℕ+ × E 𝕜 // Inv p s.1 s.2.1 s.2.2}
  have hstep : ∀ s : St, ∃ s' : St, s'.1.1 = s.1.1 + 1 ∧ s.1.2.1 ≤ s'.1.2.1 ∧ (∀ i ≤ s.1.1, f i s'.1.2.2 = f i s.1.2.2) ∧
      ∀ i ≤ s.1.2.1, (Ebasis 𝕜).coord i s'.1.2.2 = (Ebasis 𝕜).coord i s.1.2.2 := by
    rintro ⟨⟨n, N, x⟩, hs⟩
    obtain ⟨N', x', h3, h4, h5, h6⟩ := step_state p hc h1 h2 f n N x hs
    exact ⟨⟨⟨n + 1, N', x'⟩, h3⟩, rfl, h4, h5, h6⟩
  choose nxt hn hN hfx hcx using hstep
  let s0 : St := ⟨⟨0, 1, 0⟩, by simp, Subtype.ext (by simp [truncE]), Nat.one_pos⟩
  let s : ℕ → St := fun n => Nat.rec s0 (fun _ q => nxt q) n
  have hs : ∀ n, s (n + 1) = nxt (s n) := fun _ => rfl
  let N : ℕ → ℕ+ := fun n => (s n).1.2.1
  let x : ℕ → E 𝕜 := fun n => (s n).1.2.2
  have hsn : ∀ n, (s n).1.1 = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [hs, hn, ih]
  have hInv : ∀ n, Inv p n (N n) (x n) := fun n => by have := (s n).2; rwa [hsn] at this
  have hNm : Monotone N := monotone_nat_of_le_succ fun n => hN (s n)
  have hfc : ∀ i n, i ≤ n → f i (x n) = f i (x i) := by
    intro i n hin
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hin ih => exact (hfx (s n) i (by rw [hsn]; exact hin)).trans ih
  have hcc : ∀ m n, m ≤ n → ∀ i ≤ N m, (Ebasis 𝕜).coord i (x n) = (Ebasis 𝕜).coord i (x m) := by
    intro m n hmn i hi
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (hcx (s n) i (hi.trans (hNm hmn))).trans ih
  let a : ℕ+ → 𝕜 := fun i => (Ebasis 𝕜).coord i (x i)
  have ha : ∀ n, ∀ i ≤ N n, (Ebasis 𝕜).coord i (x n) = a i := by
    intro n i hi
    rcases le_total (i : ℕ) n with h | h
    · refine hcc i n h i ?_
      have : (i : ℕ) < N i := (hInv i).2.2
      exact this.le
    · exact (hcc n i h i hi).symm
  have hpart : ∀ n k, k ≤ N n → ∑ i ∈ Finset.Iic k, a i • Ebasis 𝕜 i = truncE (Finset.Iic k) (x n) := by
    intro n k hk
    rw [truncE_eq]
    exact Finset.sum_congr rfl fun i hi => by rw [ha n i ((Finset.mem_Iic.1 hi).trans hk)]
  have hxb : ∀ n, ‖x n‖ ≤ c⁻¹ := fun n => by
    rw [← one_div, le_div_iff₀ hc, mul_comm]
    refine (h1 _).trans ?_
    rw [(hInv n).1]
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  have hNat : ∀ n : ℕ, n < (N n : ℕ) := fun n => (hInv n).2.2
  obtain ⟨y, hy⟩ := isBoundedlyComplete_E a ⟨c⁻¹, fun k => by
    rw [hpart k k (hNat k).le]; exact (norm_truncE_le _ _).trans (hxb _)⟩
  have hNt : Tendsto N atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [eventually_ge_atTop (k : ℕ)] with n hn
    exact (hn.trans (hNat n).le : (k : ℕ) ≤ N n)
  have hxy : Tendsto x atTop (𝓝 y) := (hy.comp hNt).congr fun n => by
    rw [Function.comp_apply, hpart n (N n) le_rfl]; exact (hInv n).2.1
  have hpy : p y = 1 := by
    refine tendsto_nhds_unique (((continuous_p p hc h1 h2).tendsto y).comp hxy) ?_
    have h3 : Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [sub_zero] at h3
    exact h3.congr fun n => (hInv n).1.symm
  refine ⟨y, hpy, fun i => ?_⟩
  have h3 : f i y = f i (x i) := by
    refine tendsto_nhds_unique (((f i).continuous.tendsto y).comp hxy) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop i] with n hn using (hfc i n hn).symm
  rw [h3, hpy]
  refine (hf i _).trans_lt ?_
  rw [(hInv i).1]
  have : (0 : ℝ) < (1 / 2) ^ i := by positivity
  linarith

end Boundary

lemma Ebasis_ne_zero (i : ℕ+) : Ebasis 𝕜 i ≠ 0 := fun h => by
  have := coord_basis (𝕜 := 𝕜) i i
  rw [h, map_zero, if_pos rfl] at this; exact zero_ne_one this

/-- The norm on `C(K)` is attained. -/
lemma exists_norm_eq {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] (g : C(K, 𝕜)) : ∃ z, ‖g‖ = ‖g z‖ := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty g.continuous.norm.continuousOn
  exact ⟨z, le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => hz (mem_univ x)) (g.norm_coe_le_norm z)⟩

/-- `E` does not embed in `C(K)` for countable compact `K`. -/
theorem no_embedding {K : Type*} [TopologicalSpace K] [CompactSpace K] [Countable K]
    (U : E 𝕜 →L[𝕜] C(K, 𝕜)) {c : ℝ} (hc : 0 < c) (hU : ∀ x, c * ‖x‖ ≤ ‖U x‖) : False := by
  have hK : Nonempty K := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := hU (Ebasis 𝕜 1)
    have h2 : U (Ebasis 𝕜 1) = 0 := ContinuousMap.ext fun x => h.elim x
    rw [h2, norm_zero] at h1
    exact absurd h1 (not_le.2 (mul_pos hc (norm_pos_iff.2 (Ebasis_ne_zero 1))))
  obtain ⟨s, hs⟩ := exists_surjective_nat K
  let p : Seminorm 𝕜 (E 𝕜) := (normSeminorm 𝕜 C(K, 𝕜)).comp U.toLinearMap
  obtain ⟨x, hx1, hx⟩ := exists_not_attained p hc hU (C := ‖U‖) (fun x => U.le_opNorm x)
    (fun n => (delta 𝕜 (s n)).comp U) fun n x => (U x).norm_coe_le_norm _
  obtain ⟨z, hz⟩ := exists_norm_eq (U x)
  obtain ⟨n, rfl⟩ := hs z
  exact lt_irrefl _ ((hx n).trans_eq hz)

universe u

/-- An isomorphism is bounded below. -/
lemma exists_lower_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖e x‖ := by
  refine ⟨(‖(e.symm : W →L[𝕜] V)‖ + 1)⁻¹, by positivity, fun x => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have := (e.symm : W →L[𝕜] V).le_opNorm (e x)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
  nlinarith [norm_nonneg (e x)]

theorem lemma9 : Lemma9.{u} 𝕜 := by
  intro K _ _ _ _
  rintro ⟨F, ⟨e⟩⟩
  obtain ⟨c, hc, h⟩ := exists_lower_bound e
  exact no_embedding (F.subtypeL.comp (e : E 𝕜 →L[𝕜] F)) hc h

end C01
