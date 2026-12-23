import EnvelopeProb
import FluidPath
import QueueError

/-!
# The Critical Queue Over a Finite Interval (`paper/critical.tex`, Lemma 2.1)

Part 1 proves:
1. Elementary i.i.d. maximal inequalities (`iid_exp_martingale_max_le`, `iid_l2_max_le`) via
   first-hitting-time partitioning.
2. Truncated increment bounds (`truncated_net_mean_le`, `truncated_net_sq_le`) for
   `Y = max (-x) (min (B - k A) (ξ x))`, covering both `1 < α < 2` and `α ≥ 2`.
3. Small-service exponential martingale bound (`small_service_power_bound`) and
   power bound (`critical_power_bound`, `\eqref{eq:power}`).
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section Definitions

/-- Net workload increment `X_i = B_i - k A_i` at integer load `k`. -/
def netInc (k : ℕ) {Ω : Type*} (A B : ℤ → Ω → ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  B i ω - (k : ℝ) * A i ω

/-- Truncated net increment `Y_i = max (-x) (min (X_i) (ξ x))`. -/
def truncNetInc (k : ℕ) {Ω : Type*} (A B : ℤ → Ω → ℝ) (ξ x : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  max (-x) (min (netInc k A B i ω) (ξ * x))

/-- Critical `k`-server empty-start queue vector after `N` forward steps `0, ..., N - 1`. -/
def critVec (k N : ℕ) {Ω : Type*} (A B : ℤ → Ω → ℝ) (ω : Ω) : List ℝ :=
  runFrom (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (List.replicate k 0) N

/-- Critical `k`-server empty-start waiting time after `N` steps. -/
def critWait (k N : ℕ) {Ω : Type*} (A B : ℤ → Ω → ℝ) (ω : Ω) : ℝ :=
  (critVec k N A B ω).headD 0

/-- `P_n(h) = P(D_{n-1} > h x)` for the critical `k`-server queue over `N = n - 1` steps. -/
def critProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k n : ℕ)
    (A B : ℤ → Ω → ℝ) (h x : ℝ) : ℝ :=
  μ.real {ω | h * x < critWait k (n - 1) A B ω}

/-- The time scale `T(x)` from `Critical.lean` for `(A, B)` at integer load `k`. -/
def critTime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : ℤ → Ω → ℝ)
    (α : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  T α (tail μ (B 0)) (V μ (A 0) (B 0) (k : ℝ)) x

lemma measurable_netInc {Ω : Type*} [MeasurableSpace Ω] {A B : ℤ → Ω → ℝ} {k : ℕ}
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) (i : ℤ) :
    Measurable (netInc k A B i) :=
  (hB i).sub (measurable_const.mul (hA i))

lemma measurable_truncNetInc {Ω : Type*} [MeasurableSpace Ω] {A B : ℤ → Ω → ℝ} {k : ℕ}
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) (ξ x : ℝ) (i : ℤ) :
    Measurable (truncNetInc k A B ξ x i) :=
  measurable_const.max ((measurable_netInc hA hB i).min measurable_const)

end Definitions

section ElementaryBounds

/-- Universal exponential upper bound: for every `z ≤ M` with `M ≥ 0`,
    `exp z ≤ 1 + z + (z ^ 2 / 2) * exp M`. -/
lemma exp_le_one_add_add_half_sq_mul_exp {z M : ℝ} (hz : z ≤ M) (hM : 0 ≤ M) :
    Real.exp z ≤ 1 + z + z ^ 2 / 2 * Real.exp M := by
  by_cases hz0 : 0 ≤ z
  · have h1 := exp_sub_one_sub_le_half_sq_mul_exp hz0
    have h2 : Real.exp z ≤ Real.exp M := Real.exp_le_exp.mpr hz
    have h3 : z ^ 2 / 2 * Real.exp z ≤ z ^ 2 / 2 * Real.exp M :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  · -- For z < 0: 1 + z + z^2 / 2 - exp z is antitone (derivative 1 + z - exp z ≤ 0), so ≥ f(0) = 0!
    push Not at hz0
    let f : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
    have hderiv : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        have hpow := (hasDerivAt_pow 2 t).div_const 2
        have hval : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
        rwa [hval] at hpow
      exact (h1.add h2).sub (Real.hasDerivAt_exp t)
    have hanti : Antitone f := by
      refine antitone_of_deriv_nonpos (fun t => (hderiv t).differentiableAt) (fun t => ?_)
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp t]
    have hf0 : f 0 ≤ f z := hanti hz0.le
    have h0 : f 0 = 0 := by simp [f]
    have hneg : Real.exp z ≤ 1 + z + z ^ 2 / 2 := by
      dsimp only [f] at hf0 h0; linarith
    have hexpM : 1 ≤ Real.exp M := Real.one_le_exp hM
    nlinarith [sq_nonneg z]

/-- Simple elementary bound on `a^{1/2} * log^2(1 / a)` and `a * log(1 / a)` for `0 < a ≤ 1`. -/
lemma mul_log_inv_le {a : ℝ} (ha0 : 0 < a) (_ha1 : a ≤ 1) :
    a * Real.log (1 / a) ≤ 1 := by
  have hlog : Real.log (1 / a) ≤ 1 / a - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos one_pos ha0)
    linarith
  have h1 : a * Real.log (1 / a) ≤ a * (1 / a - 1) := mul_le_mul_of_nonneg_left hlog ha0.le
  have h2 : a * (1 / a - 1) = 1 - a := by field_simp
  linarith

lemma rpow_half_mul_log_inv_sq_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a ^ ((1 : ℝ) / 2) * (Real.log (1 / a)) ^ 2 ≤ 16 := by
  -- Use log u ≤ 4 * u^(1/4) for u = 1 / a ≥ 1 (since log (u^(1/4)) ≤ u^(1/4))!
  have hu : 1 ≤ 1 / a := (one_le_div ha0).mpr ha1
  have hu_pos : 0 < 1 / a := div_pos one_pos ha0
  have hq : Real.log ((1 / a) ^ ((1 : ℝ) / 4)) ≤ (1 / a) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ((1 : ℝ) / 4))
    linarith
  rw [Real.log_rpow hu_pos] at hq
  have hlog_le : Real.log (1 / a) ≤ 4 * (1 / a) ^ ((1 : ℝ) / 4) := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg hu
  have hsq : (Real.log (1 / a)) ^ 2 ≤ 16 * ((1 / a) ^ ((1 : ℝ) / 4)) ^ 2 := by
    nlinarith [sq_nonneg (4 * (1 / a) ^ ((1 : ℝ) / 4) - Real.log (1 / a))]
  have hpow2 : ((1 / a) ^ ((1 : ℝ) / 4)) ^ 2 = (1 / a) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
  rw [hpow2] at hsq
  have hprod : a ^ ((1 : ℝ) / 2) * (1 / a) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow ha0.le hu_pos.le, mul_one_div_cancel ha0.ne', Real.one_rpow]
  calc a ^ ((1 : ℝ) / 2) * (Real.log (1 / a)) ^ 2
      ≤ a ^ ((1 : ℝ) / 2) * (16 * (1 / a) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg ha0.le _)
    _ = 16 * (a ^ ((1 : ℝ) / 2) * (1 / a) ^ ((1 : ℝ) / 2)) := by ring
    _ = 16 := by rw [hprod, mul_one]

/-- Integrability and product expectation for a finite product of independent integrable random variables. -/
private lemma iIndepFun_integrable_and_integral_finset_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι]
    {Z : ι → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_int : ∀ i, Integrable (Z i) μ)
    (hZ_ind : iIndepFun Z μ) (S : Finset ι) :
    Integrable (fun ω => ∏ i ∈ S, Z i ω) μ ∧
    ∫ ω, (∏ i ∈ S, Z i ω) ∂μ = ∏ i ∈ S, ∫ ω, Z i ω ∂μ := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s has ih =>
    have hdisj : Disjoint ({a} : Finset ι) s := by simpa using has
    have hind_a := hZ_ind.indepFun_finset ({a} : Finset ι) s hdisj hZ_meas
    let φ₁ : (({a} : Finset ι) → ℝ) → ℝ := fun v => v ⟨a, Finset.mem_singleton_self a⟩
    let φ₂ : (s → ℝ) → ℝ := fun v => ∏ i : s, v i
    have hind_pair : IndepFun (Z a) (fun ω => ∏ i ∈ s, Z i ω) μ := by
      have hφ₁_m : Measurable φ₁ := measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι))
      have hφ₂_m : Measurable φ₂ := Finset.measurable_prod (Finset.univ : Finset s) fun i _ => measurable_pi_apply i
      have hcomp := hind_a.comp hφ₁_m hφ₂_m
      have h1 : (φ₁ ∘ fun ω (i : ({a} : Finset ι)) => Z i.1 ω) = Z a := rfl
      have h2 : (φ₂ ∘ fun ω (i : s) => Z i.1 ω) = (fun ω => ∏ i ∈ s, Z i ω) := by
        ext ω; exact Finset.prod_coe_sort s (fun i => Z i ω)
      simpa only [h1, h2] using hcomp
    have hprod_eq : (fun ω => ∏ i ∈ insert a s, Z i ω) = (fun ω => Z a ω * ∏ i ∈ s, Z i ω) := by
      ext ω; exact Finset.prod_insert has
    rw [hprod_eq, Finset.prod_insert has]
    refine ⟨hind_pair.integrable_mul (hZ_int a) ih.1, ?_⟩
    rw [hind_pair.integral_fun_mul_eq_mul_integral (hZ_int a).aestronglyMeasurable ih.1.aestronglyMeasurable, ih.2]

/-- First-hitting-time Doob maximal inequality for products of independent nonnegative
    random variables `Z_0, ..., Z_{N-1}` with `E[Z_i] = 1`. -/
theorem iid_prod_max_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {Z : Fin N → Ω → ℝ}
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_nn : ∀ i ω, 0 ≤ Z i ω)
    (hZ_int : ∀ i, Integrable (Z i) μ)
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 1)
    (hZ_ind : iIndepFun Z μ)
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | ∃ j : Fin (N + 1), lam ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < j.1), Z i ω} ≤
      1 / lam := by
  let M : ℕ → Ω → ℝ := fun j ω =>
    ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < j), Z i ω
  have hM_nn : ∀ j ω, 0 ≤ M j ω := fun j ω => Finset.prod_nonneg fun i _ => hZ_nn i ω
  have hM_meas : ∀ j, Measurable (M j) := fun j =>
    Finset.measurable_prod _ fun i _ => hZ_meas i
  -- First hitting sets A_j = {M_j ≥ lam ∧ ∀ r < j, M_r < lam} for j = 0, ..., N
  let A : Fin (N + 1) → Set Ω := fun j =>
    {ω | lam ≤ M j.1 ω ∧ ∀ r : Fin (N + 1), r.1 < j.1 → M r.1 ω < lam}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j => by
    refine (measurableSet_le measurable_const (hM_meas j.1)).inter ?_
    have hEq : {ω | ∀ r : Fin (N + 1), r.1 < j.1 → M r.1 ω < lam} =
        ⋂ r : {r : Fin (N + 1) // r.1 < j.1}, {ω | M r.1.1 ω < lam} := by ext ω; simp
    change MeasurableSet {ω | ∀ r : Fin (N + 1), r.1 < j.1 → M r.1 ω < lam}
    rw [hEq]
    exact MeasurableSet.iInter fun r => measurableSet_lt (hM_meas r.1.1) measurable_const
  have hA_disj : Pairwise (fun j₁ j₂ : Fin (N + 1) => Disjoint (A j₁) (A j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact not_lt_of_ge h1.1 (h2.2 j₁ hlt)
    · exact not_lt_of_ge h2.1 (h1.2 j₂ hgt)
  have hcov : {ω | ∃ j : Fin (N + 1), lam ≤ M j.1 ω} = ⋃ j : Fin (N + 1), A j := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨j, hj⟩
      have hex : ∃ m : ℕ, m ≤ N ∧ lam ≤ M m ω := ⟨j.1, Nat.le_of_lt_succ j.2, hj⟩
      let m₀ := Nat.find hex
      have hm₀ := Nat.find_spec hex
      refine ⟨⟨m₀, Nat.lt_succ_of_le hm₀.1⟩, hm₀.2, fun r hr => ?_⟩
      by_contra hge; push Not at hge
      exact Nat.find_min hex hr ⟨Nat.le_of_lt_succ r.2, hge⟩
    · rintro ⟨j, hj, _⟩; exact ⟨j, hj⟩
  -- For each j, M_N = M_j * tail_j with tail_j independent of (1_{A_j} * M_j) and E[tail_j] = 1!
  have hMN_props := iIndepFun_integrable_and_integral_finset_prod hZ_meas hZ_int hZ_ind
    (Finset.univ.filter (fun i : Fin N => i.1 < N))
  have hMN_int : Integrable (M N) μ := hMN_props.1
  have hMN_mean : ∫ ω, M N ω ∂μ = 1 := by
    rw [show ∫ ω, M N ω ∂μ = ∫ ω, ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < N), Z i ω ∂μ from rfl,
      hMN_props.2]
    simp [hZ_mean]
  have hstep : ∀ j : Fin (N + 1), lam * μ.real (A j) ≤ ∫ ω in A j, M N ω ∂μ := by
    intro j
    let S₁ : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < j.1)
    let S₂ : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => j.1 ≤ i.1)
    let tail_j : Ω → ℝ := fun ω => ∏ i ∈ S₂, Z i ω
    have hM_split : ∀ ω, M N ω = M j.1 ω * tail_j ω := fun ω => by
      dsimp only [M, tail_j, S₂]
      rw [← Finset.prod_union]
      · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun _ => lt_or_ge i.1 j.1, fun _ => i.2⟩
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
    let φ₁ : (S₁ → ℝ) → ℝ := fun v =>
      let mval : ℕ → ℝ := fun r => ∏ i : S₁, if i.1.1 < r then v i else 1
      if lam ≤ mval j.1 ∧ ∀ r : Fin (N + 1), r.1 < j.1 → mval r.1 < lam then mval j.1 else 0
    let φ₂ : (S₂ → ℝ) → ℝ := fun v => ∏ i : S₂, v i
    have hφ₁_meas : Measurable φ₁ := by
      have hmval : ∀ r : ℕ, Measurable (fun v : S₁ → ℝ => ∏ i : S₁, if i.1.1 < r then v i else 1) := fun r =>
        Finset.measurable_prod _ fun i _ => by
          by_cases h : i.1.1 < r
          · simp only [h, ↓reduceIte]; exact measurable_pi_apply i
          · simp only [h, ↓reduceIte]; exact measurable_const
      refine Measurable.ite ?_ (hmval j.1) measurable_const
      refine (measurableSet_le measurable_const (hmval j.1)).inter ?_
      have hEq : {v : S₁ → ℝ | ∀ r : Fin (N + 1), r.1 < j.1 → (∏ i : S₁, if i.1.1 < r.1 then v i else 1) < lam} =
          ⋂ r : {r : Fin (N + 1) // r.1 < j.1},
            {v : S₁ → ℝ | (∏ i : S₁, if i.1.1 < r.1.1 then v i else 1) < lam} := by ext v; simp
      change MeasurableSet {v : S₁ → ℝ | ∀ r : Fin (N + 1), r.1 < j.1 → (∏ i : S₁, if i.1.1 < r.1 then v i else 1) < lam}
      rw [hEq]
      exact MeasurableSet.iInter fun r => measurableSet_lt (hmval r.1.1) measurable_const
    have hφ₂_meas : Measurable φ₂ := Finset.measurable_prod _ fun i _ => measurable_pi_apply i
    have hind_φ := hZ_ind.indepFun_finset S₁ S₂ hS_disj (fun i => hZ_meas i) |>.comp hφ₁_meas hφ₂_meas
    have hφ₁_eq : (φ₁ ∘ fun ω (i : S₁) => Z i.1 ω) = (A j).indicator (M j.1) := by
      ext ω
      have hmval_eq : ∀ r ≤ j.1, (∏ i : S₁, if i.1.1 < r then Z i.1 ω else 1) = M r ω := fun r hr => by
        dsimp only [M]
        rw [Finset.prod_coe_sort S₁ (fun i => if i.1 < r then Z i ω else 1), ← Finset.prod_filter]
        congr 1; ext i; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hr, h⟩⟩
      have hcond_iff : (lam ≤ (∏ i : S₁, if i.1.1 < j.1 then Z i.1 ω else 1) ∧
            ∀ r : Fin (N + 1), r.1 < j.1 → (∏ i : S₁, if i.1.1 < r.1 then Z i.1 ω else 1) < lam) ↔
            ω ∈ A j := by
        rw [hmval_eq j.1 le_rfl]
        refine and_congr Iff.rfl (forall_congr' fun r => imp_congr_right fun hr => ?_)
        rw [hmval_eq r.1 hr.le]
      dsimp only [Function.comp, φ₁]
      by_cases hω : ω ∈ A j
      · rw [if_pos (hcond_iff.mpr hω), hmval_eq j.1 le_rfl, Set.indicator_of_mem hω]
      · rw [if_neg (fun h => hω (hcond_iff.mp h)), Set.indicator_of_notMem hω]
    have hφ₂_eq : (φ₂ ∘ fun ω (i : S₂) => Z i.1 ω) = tail_j := by
      ext ω; dsimp only [Function.comp, φ₂, tail_j, S₂]
      exact Finset.prod_coe_sort S₂ (fun i => Z i ω)
    rw [hφ₁_eq, hφ₂_eq] at hind_φ
    have htail_props := iIndepFun_integrable_and_integral_finset_prod hZ_meas hZ_int hZ_ind S₂
    have htail_int : Integrable tail_j μ := htail_props.1
    have htail_mean : ∫ ω, tail_j ω ∂μ = 1 := by
      rw [show ∫ ω, tail_j ω ∂μ = ∫ ω, ∏ i ∈ S₂, Z i ω ∂μ from rfl, htail_props.2]
      simp [hZ_mean]
    have hMj_int : Integrable (M j.1) μ :=
      (iIndepFun_integrable_and_integral_finset_prod hZ_meas hZ_int hZ_ind S₁).1
    have hind_int : ∫ ω, ((A j).indicator (M j.1) ω) * tail_j ω ∂μ =
        (∫ ω, (A j).indicator (M j.1) ω ∂μ) * (∫ ω, tail_j ω ∂μ) :=
      hind_φ.integral_fun_mul_eq_mul_integral
        (hMj_int.indicator (hA_meas j)).aestronglyMeasurable htail_int.aestronglyMeasurable
    have hset_eq : ∫ ω in A j, M N ω ∂μ = ∫ ω, ((A j).indicator (M j.1) ω) * tail_j ω ∂μ := by
      rw [← integral_indicator (hA_meas j)]
      congr 1; ext ω
      by_cases hω : ω ∈ A j
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hM_split]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
    rw [hset_eq, hind_int, htail_mean, mul_one, integral_indicator (hA_meas j)]
    have hle_lam : ∫ ω in A j, (lam : ℝ) ∂μ ≤ ∫ ω in A j, M j.1 ω ∂μ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hMj_int.integrableOn
        (hA_meas j) (fun ω hω => hω.1)
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle_lam
  -- Sum over j ∈ Fin (N + 1) using disjointness!
  have hsum_le : ∑ j : Fin (N + 1), lam * μ.real (A j) ≤ 1 := by
    have hunion_eq : (⋃ j : Fin (N + 1), A j) = ⋃ j ∈ (Finset.univ : Finset (Fin (N + 1))), A j := by simp
    calc ∑ j : Fin (N + 1), lam * μ.real (A j)
        ≤ ∑ j : Fin (N + 1), ∫ ω in A j, M N ω ∂μ := Finset.sum_le_sum fun j _ => hstep j
      _ = ∫ ω in (⋃ j : Fin (N + 1), A j), M N ω ∂μ := by
          rw [hunion_eq, integral_biUnion_finset Finset.univ (fun j _ => hA_meas j)
            (fun j₁ _ j₂ _ hne => hA_disj hne) (fun j _ => hMN_int.integrableOn)]
      _ ≤ ∫ ω, M N ω ∂μ := setIntegral_le_integral hMN_int (ae_of_all _ (hM_nn N))
      _ = 1 := hMN_mean
  have hmeas_union : μ.real (⋃ j : Fin (N + 1), A j) = ∑ j : Fin (N + 1), μ.real (A j) := by
    rw [measureReal_def, measure_iUnion hA_disj hA_meas, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
    rfl
  rw [hcov, hmeas_union]
  rw [← Finset.mul_sum] at hsum_le
  exact (le_div_iff₀' hlam).mpr hsum_le

end ElementaryBounds

section TruncatedMoments

/-- Upper bound on `E[truncNetInc k A B ξ x 0]`: at integer load `k`, `E[Y] = O(x F(x))`. -/
theorem truncated_net_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ x in atTop, ∀ ξ : ℝ, 0 < ξ →
      ∫ ω, truncNetInc k A B ξ x 0 ω ∂μ ≤ C * x * tail μ (B 0) x := by
  have hα0 : 0 < α := by linarith
  set ζ : ℝ := (α - 1) / 2
  have hζ : 0 < ζ := by dsimp only [ζ]; linarith
  obtain ⟨x₀, hx₀, _, _, C₂, hC₂, hpot⟩ :=
    regularServiceTail_potter_ge_one hα0 (tail_antitone μ (B 0)) hF hζ
  have hneg_o := net_neg_tail_littleO hk hα hQ hF hlight
  have hneg_ev : ∀ᶠ u in atTop, tail μ (fun ω => -(netInc k A B 0 ω)) u ≤ tail μ (B 0) u := by
    have h1 := hneg_o.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1, regularServiceTail_pos hF] with u hu hFu
    have hset : {ω | B 0 ω - (k : ℝ) * A 0 ω < -u} = {ω | u < -(netInc k A B 0 ω)} := by
      ext ω; unfold netInc; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
    rw [hset] at hu
    have hlt := (div_lt_one hFu).mp hu
    exact hlt.le
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hneg_ev
  set C_m : ℝ := C₂ / (α - 1 - ζ)
  have hC_m : 0 < C_m := div_pos hC₂ (by dsimp only [ζ]; linarith)
  refine ⟨C_m, hC_m, ?_⟩
  filter_upwards [eventually_ge_atTop (max x₀ (max x₁ 1)), regularServiceTail_pos hF] with x hx hFx ξ hξ
  have hx₀_le : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx₁_le : x₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  -- Step 1: E[X] = 0
  have hX_int : Integrable (netInc k A B 0) μ :=
    hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
  have hX_mean : ∫ ω, netInc k A B 0 ω ∂μ = 0 := by
    unfold netInc
    rw [integral_sub hQ.integrableB (hQ.integrableA.const_mul (k : ℝ)),
      integral_const_mul, hQ.meanB, hQ.meanA]
    ring
  -- Step 2: Y - X ≤ max 0 (-X - x) pointwise!
  let R : Ω → ℝ := fun ω => max 0 (-(netInc k A B 0 ω) - x)
  have hR_nn : ∀ ω, 0 ≤ R ω := fun ω => le_max_left 0 _
  have hR_meas : Measurable R :=
    measurable_const.max ((measurable_netInc hQ.measurableA hQ.measurableB 0).neg.sub measurable_const)
  have hR_int : Integrable R μ := by
    refine Integrable.mono' (hX_int.abs.add (integrable_const |x|)) hR_meas.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hR_nn ω)]
    refine max_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    change -(netInc k A B 0 ω) - x ≤ |netInc k A B 0 ω| + |x|
    have h1 := neg_le_abs (netInc k A B 0 ω)
    have h2 := neg_le_abs x
    linarith
  have hY_int : Integrable (truncNetInc k A B ξ x 0) μ := by
    refine Integrable.mono' (integrable_const (max x (ξ * x)))
      (measurable_truncNetInc hQ.measurableA hQ.measurableB ξ x 0).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [truncNetInc]
    constructor
    · linarith [le_max_left (-x) (min (netInc k A B 0 ω) (ξ * x)), le_max_left x (ξ * x)]
    · exact max_le (by linarith [le_max_left x (ξ * x)]) ((min_le_right _ _).trans (le_max_right x (ξ * x)))
  have hY_le_XR : ∀ ω, truncNetInc k A B ξ x 0 ω ≤ netInc k A B 0 ω + R ω := fun ω => by
    dsimp only [truncNetInc, R]
    refine max_le ?_ ?_
    · linarith [le_max_right (0 : ℝ) (-(netInc k A B 0 ω) - x)]
    · linarith [min_le_left (netInc k A B 0 ω) (ξ * x), le_max_left (0 : ℝ) (-(netInc k A B 0 ω) - x)]
  have hint_le : ∫ ω, truncNetInc k A B ξ x 0 ω ∂μ ≤ ∫ ω, R ω ∂μ := by
    have h1 := integral_mono hY_int (hX_int.add hR_int) hY_le_XR
    simp only [Pi.add_apply] at h1
    rw [integral_add hX_int hR_int, hX_mean, zero_add] at h1
    exact h1
  -- Step 3: Layercake E[R] = ∫_{t > 0} P(-X > x + t) dt ≤ ∫_{u > x} F(u) du ≤ C_m * x * F(x)!
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hR_nn) hR_meas.aemeasurable one_pos
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul] at hlayer
  have hR_toReal : ∫ ω, R ω ∂μ = (∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < R ω}).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hR_nn) hR_meas.aestronglyMeasurable]
    exact congrArg ENNReal.toReal hlayer
  have hset_eq : ∀ t > 0, {ω | t < R ω} = {ω | x + t < -(netInc k A B 0 ω)} := fun t ht => by
    ext ω; dsimp only [R, Set.mem_setOf_eq]
    rw [lt_max_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro h; right; linarith
  have hlint_le : ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < R ω} ≤
      ENNReal.ofReal (C_m * x * tail μ (B 0) x) := by
    have hstep1 : ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < R ω} ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (C₂ * tail μ (B 0) x * ((x + t) / x) ^ (-α + ζ)) := by
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      rw [hset_eq t ht_pos]
      have hxt_ge : x₁ ≤ x + t := by linarith
      have hneg_bd : tail μ (fun ω => -(netInc k A B 0 ω)) (x + t) ≤ tail μ (B 0) (x + t) :=
        hx₁ (x + t) hxt_ge
      have hu_ge1 : 1 ≤ (x + t) / x := (one_le_div hx_pos).mpr (by linarith)
      have hpot_bd := (hpot x hx₀_le ((x + t) / x) hu_ge1).2
      rw [div_mul_cancel₀ _ hx_pos.ne'] at hpot_bd
      have hF_bd : tail μ (B 0) (x + t) ≤ C₂ * tail μ (B 0) x * ((x + t) / x) ^ (-α + ζ) := by
        have h1 := (div_le_iff₀ hFx).mp hpot_bd
        linarith
      have hmeas_eq : μ {ω | x + t < -(netInc k A B 0 ω)} =
          ENNReal.ofReal (tail μ (fun ω => -(netInc k A B 0 ω)) (x + t)) := by
        unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rw [hmeas_eq]
      exact ENNReal.ofReal_le_ofReal (hneg_bd.trans hF_bd)
    refine hstep1.trans ?_
    -- Evaluate ∫_{t > 0} ((x + t)/x)^(-α + ζ) dt = x / (α - 1 - ζ) via translation u = x + t!
    have hexp : -α + ζ < -1 := by dsimp only [ζ]; linarith
    have hint_u : IntegrableOn (fun u : ℝ => u ^ (-α + ζ)) (Set.Ioi x) volume :=
      integrableOn_Ioi_rpow_of_lt hexp hx_pos
    have hval_u : ∫ u in Set.Ioi x, u ^ (-α + ζ) = x ^ (-α + ζ + 1) / (α - 1 - ζ) := by
      rw [integral_Ioi_rpow_of_lt hexp hx_pos]
      have hne : α - 1 - ζ ≠ 0 := by dsimp only [ζ]; linarith
      have hne' : -α + ζ + 1 ≠ 0 := by linarith
      field_simp; ring
    have hcongr_t : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (C₂ * tail μ (B 0) x * ((x + t) / x) ^ (-α + ζ)) =
        ENNReal.ofReal (C₂ * tail μ (B 0) x * x ^ (α - ζ)) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((x + t) ^ (-α + ζ)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hxt_pos : 0 < x + t := by linarith [Set.mem_Ioi.mp ht]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow hxt_pos.le hx_pos.le]
      have hdiv_eq : (x + t) ^ (-α + ζ) / x ^ (-α + ζ) = x ^ (α - ζ) * (x + t) ^ (-α + ζ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, show -(-α + ζ) = α - ζ by ring, mul_comm]
      rw [hdiv_eq]; ring
    rw [hcongr_t]
    have hshift : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((x + t) ^ (-α + ζ)) =
        ∫⁻ u in Set.Ioi x, ENNReal.ofReal (u ^ (-α + ζ)) := by
      have hmp := measurePreserving_add_left (volume : Measure ℝ) x
      have hpre : (fun t : ℝ => x + t) ⁻¹' Set.Ioi x = Set.Ioi (0 : ℝ) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      rw [← hpre]
      exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft x)
        (fun u : ℝ => ENNReal.ofReal (u ^ (-α + ζ))) (Set.Ioi x)
    rw [hshift]
    have hnn_u : ∀ᵐ u ∂(volume.restrict (Set.Ioi x)), 0 ≤ u ^ (-α + ζ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu => Real.rpow_nonneg (lt_trans hx_pos hu).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, hval_u,
      ← ENNReal.ofReal_mul (by positivity)]
    have hpow_simp : x ^ (α - ζ) * x ^ (-α + ζ + 1) = x := by
      rw [← Real.rpow_add hx_pos, show (α - ζ) + (-α + ζ + 1) = 1 by ring, Real.rpow_one]
    have hfin_eq : C₂ * tail μ (B 0) x * x ^ (α - ζ) * (x ^ (-α + ζ + 1) / (α - 1 - ζ)) =
        C_m * x * tail μ (B 0) x := by
      dsimp only [C_m]
      calc C₂ * tail μ (B 0) x * x ^ (α - ζ) * (x ^ (-α + ζ + 1) / (α - 1 - ζ))
          = C₂ / (α - 1 - ζ) * (x ^ (α - ζ) * x ^ (-α + ζ + 1)) * tail μ (B 0) x := by ring
        _ = C₂ / (α - 1 - ζ) * x * tail μ (B 0) x := by rw [hpow_simp]
    rw [hfin_eq]
  have hR_le : ∫ ω, R ω ∂μ ≤ C_m * x * tail μ (B 0) x := by
    rw [hR_toReal]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  exact hint_le.trans hR_le

/-- Upper bound on `E[(truncNetInc k A B ξ x 0)^2]` and properties of `critTime`:
    for both `1 < α < 2` and `α ≥ 2`, `E[Y^2] = O(x^2 / T(x))` and `T(x) * F(x) ≤ 2`. -/
theorem truncated_net_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ x in atTop,
      0 < critTime μ A B α k x ∧
      critTime μ A B α k x * tail μ (B 0) x ≤ 2 ∧
      ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
        ∫ ω, (truncNetInc k A B ξ x 0 ω) ^ 2 ∂μ ≤ C * x ^ 2 / critTime μ A B α k x := by
  -- Pointwise: Y^2 ≤ indicator {|X| ≤ x} X^2 + x^2 * indicator {x < |X|} 1
  have hpointwise : ∀ x : ℝ, 0 < x → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      ∫ ω, (truncNetInc k A B ξ x 0 ω) ^ 2 ∂μ ≤
        V μ (A 0) (B 0) (k : ℝ) x + x ^ 2 * μ.real {ω | x < |netInc k A B 0 ω|} := by
    intro x hx ξ hξ hξ1
    have hX_meas : Measurable (netInc k A B 0) := measurable_netInc hQ.measurableA hQ.measurableB 0
    have hX_abs_meas : Measurable (fun ω => |netInc k A B 0 ω|) := continuous_abs.measurable.comp hX_meas
    have hY_meas : Measurable (truncNetInc k A B ξ x 0) :=
      measurable_truncNetInc hQ.measurableA hQ.measurableB ξ x 0
    have hY_abs : ∀ ω, |truncNetInc k A B ξ x 0 ω| ≤ x := fun ω => by
      rw [abs_le]; dsimp only [truncNetInc]
      exact ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans (by nlinarith))⟩
    have hY_sq_int : Integrable (fun ω => (truncNetInc k A B ξ x 0 ω) ^ 2) μ := by
      refine Integrable.mono' (integrable_const (x ^ 2)) (hY_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hY_abs ω) 2
    have hV_int : Integrable (Set.indicator {ω | |netInc k A B 0 ω| ≤ x}
        (fun ω => (netInc k A B 0 ω) ^ 2)) μ := by
      refine Integrable.mono' (integrable_const (x ^ 2))
        (((hX_meas.pow_const 2).indicator (measurableSet_le hX_abs_meas measurable_const)).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      by_cases hle : |netInc k A B 0 ω| ≤ x
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ x} from hle),
          Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ x} from hle), norm_zero]; positivity
    have hind_int : Integrable (Set.indicator {ω | x < |netInc k A B 0 ω|} (fun _ : Ω => x ^ 2)) μ :=
      (integrable_const (x ^ 2)).indicator (measurableSet_lt measurable_const hX_abs_meas)
    have hpw : ∀ ω, (truncNetInc k A B ξ x 0 ω) ^ 2 ≤
        Set.indicator {ω | |netInc k A B 0 ω| ≤ x} (fun ω => (netInc k A B 0 ω) ^ 2) ω +
        Set.indicator {ω | x < |netInc k A B 0 ω|} (fun _ : Ω => x ^ 2) ω := fun ω => by
      by_cases hle : |netInc k A B 0 ω| ≤ x
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ x} from hle),
          Set.indicator_of_notMem (show ω ∉ {ω | x < |netInc k A B 0 ω|} from not_lt_of_ge hle), add_zero]
        have habs_le : |truncNetInc k A B ξ x 0 ω| ≤ |netInc k A B 0 ω| := by
          rw [abs_le]; dsimp only [truncNetInc]
          have h1 := abs_le.mp hle
          constructor
          · refine le_max_iff.mpr (Or.inr (le_min ?_ ?_))
            · linarith [neg_abs_le (netInc k A B 0 ω)]
            · linarith [abs_nonneg (netInc k A B 0 ω), mul_pos hξ hx]
          · refine max_le (by linarith [abs_nonneg (netInc k A B 0 ω)]) ?_
            exact (min_le_left _ _).trans (le_abs_self _)
        rw [← sq_abs (truncNetInc k A B ξ x 0 ω), ← sq_abs (netInc k A B 0 ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      · have hgt : x < |netInc k A B 0 ω| := lt_of_not_ge hle
        rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ x} from hle),
          Set.indicator_of_mem (show ω ∈ {ω | x < |netInc k A B 0 ω|} from hgt), zero_add, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY_abs ω) 2
    have hmono := integral_mono hY_sq_int (hV_int.add hind_int) hpw
    simp only [Pi.add_apply] at hmono
    rw [integral_add hV_int hind_int, integral_indicator_const (x ^ 2)
      (measurableSet_lt measurable_const hX_abs_meas), smul_eq_mul, mul_comm] at hmono
    exact hmono
  -- Split into α < 2 vs 2 ≤ α!
  by_cases hα2 : α < 2
  · -- Case 1 < α < 2: critTime = 1 / F(x), bound V(x) = O(x^2 F(x)) via layercake!
    have hα0 : 0 < α := by linarith
    set ζ : ℝ := (2 - α) / 2
    have hζ : 0 < ζ := by dsimp only [ζ]; linarith
    obtain ⟨x₀, hx₀, C₁, hC₁, _, _, hpot⟩ :=
      regularServiceTail_potter_ge_one hα0 (tail_antitone μ (B 0)) hF hζ
    have habs_ev : ∀ᶠ u in atTop, μ.real {ω | u < |netInc k A B 0 ω|} ≤ 2 * tail μ (B 0) u := by
      have h1 := (net_abs_tail_equiv hk hα hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
      filter_upwards [h1, regularServiceTail_pos hF] with u hu hFu
      exact ((div_lt_iff₀ hFu).mp hu).le
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp habs_ev
    set x_cut : ℝ := max x₀ (max x₁ 1)
    have hx_cut_pos : 0 < x_cut := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
    -- x^2 F(x) → ∞ when α < 2!
    have hx2F_atTop : ∀ᶠ x in atTop, x_cut ^ 2 ≤ x ^ 2 * tail μ (B 0) x := by
      obtain ⟨x₂, hx₂, hFx₂⟩ := (eventually_ge_atTop x_cut |>.and (regularServiceTail_pos hF)).exists
      have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx_cut_pos hx₂
      have hpow_top : Tendsto (fun x : ℝ => C₁ * tail μ (B 0) x₂ * x₂ ^ (α + ζ) * x ^ (2 - α - ζ)) atTop atTop :=
        (tendsto_rpow_atTop (by dsimp only [ζ]; linarith)).const_mul_atTop (by positivity)
      filter_upwards [hpow_top.eventually_ge_atTop (x_cut ^ 2), eventually_ge_atTop x₂] with x hx_big hx_ge
      have hu : 1 ≤ x / x₂ := (one_le_div hx₂_pos).mpr hx_ge
      have hpot1 := (hpot x₂ ((le_max_left _ _).trans hx₂) (x / x₂) hu).1
      rw [div_mul_cancel₀ _ hx₂_pos.ne'] at hpot1
      have hFx_ge : C₁ * tail μ (B 0) x₂ * (x / x₂) ^ (-α - ζ) ≤ tail μ (B 0) x := by
        have h1 := (le_div_iff₀ hFx₂).mp hpot1
        linarith
      have hmul : C₁ * tail μ (B 0) x₂ * x₂ ^ (α + ζ) * x ^ (2 - α - ζ) ≤ x ^ 2 * tail μ (B 0) x := by
        have hx_pos : 0 < x := lt_of_lt_of_le hx₂_pos hx_ge
        have hdiv : x ^ 2 * (x / x₂) ^ (-α - ζ) = x₂ ^ (α + ζ) * x ^ (2 - α - ζ) := by
          rw [Real.div_rpow hx_pos.le hx₂_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx₂_pos.le,
            show -(-α - ζ) = α + ζ by ring, ← Real.rpow_natCast x 2]
          calc x ^ ((2 : ℕ) : ℝ) * (x ^ (-α - ζ) * x₂ ^ (α + ζ))
              = x₂ ^ (α + ζ) * (x ^ ((2 : ℕ) : ℝ) * x ^ (-α - ζ)) := by ring
            _ = x₂ ^ (α + ζ) * x ^ (((2 : ℕ) : ℝ) + (-α - ζ)) := by rw [← Real.rpow_add hx_pos]
            _ = x₂ ^ (α + ζ) * x ^ (2 - α - ζ) := by congr 1; congr 1; push_cast; ring
        have h2 := mul_le_mul_of_nonneg_left hFx_ge (sq_nonneg x)
        calc C₁ * tail μ (B 0) x₂ * x₂ ^ (α + ζ) * x ^ (2 - α - ζ)
            = C₁ * tail μ (B 0) x₂ * (x₂ ^ (α + ζ) * x ^ (2 - α - ζ)) := by ring
          _ = C₁ * tail μ (B 0) x₂ * (x ^ 2 * (x / x₂) ^ (-α - ζ)) := by rw [← hdiv]
          _ = x ^ 2 * (C₁ * tail μ (B 0) x₂ * (x / x₂) ^ (-α - ζ)) := by ring
          _ ≤ x ^ 2 * tail μ (B 0) x := h2
      exact hx_big.trans hmul
    set C_big : ℝ := 1 + 4 / (C₁ * (2 - α - ζ)) + 2
    have hC_big : 0 < C_big := by
      have h2az : 0 < 2 - α - ζ := by dsimp only [ζ]; linarith
      dsimp only [C_big]; positivity
    refine ⟨C_big, hC_big, ?_⟩
    filter_upwards [eventually_ge_atTop x_cut, regularServiceTail_pos hF, habs_ev, hx2F_atTop]
      with x hx_ge hFx habs hx2F
    have hx_pos : 0 < x := lt_of_lt_of_le hx_cut_pos hx_ge
    have hT_eq : critTime μ A B α k x = 1 / tail μ (B 0) x := by
      unfold critTime T; rw [if_pos hα2]
    refine ⟨by rw [hT_eq]; positivity, by rw [hT_eq, one_div_mul_cancel hFx.ne']; norm_num, fun ξ hξ hξ1 => ?_⟩
    rw [hT_eq, show C_big * x ^ 2 / (1 / tail μ (B 0) x) = C_big * x ^ 2 * tail μ (B 0) x by field_simp]
    -- Bound V(x) via layercake on Z = min |X| x (b = 2)!
    let Z : Ω → ℝ := fun ω => Set.indicator {ω | |netInc k A B 0 ω| ≤ x} (fun ω => |netInc k A B 0 ω|) ω
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hX_meas : Measurable (netInc k A B 0) := measurable_netInc hQ.measurableA hQ.measurableB 0
    have hX_abs_meas : Measurable (fun ω => |netInc k A B 0 ω|) := continuous_abs.measurable.comp hX_meas
    have hZ_meas : Measurable Z :=
      hX_abs_meas.indicator (measurableSet_le hX_abs_meas measurable_const)
    have hV_eq_Z2 : V μ (A 0) (B 0) (k : ℝ) x = ∫ ω, (Z ω) ^ (2 : ℝ) ∂μ := by
      unfold V; refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change {ω | |netInc k A B 0 ω| ≤ x}.indicator (fun ω => (netInc k A B 0 ω) ^ (2 : ℕ)) ω = (Z ω) ^ (2 : ℝ)
      by_cases hle : |netInc k A B 0 ω| ≤ x
      · have hmem : ω ∈ {ω | |netInc k A B 0 ω| ≤ x} := hle
        dsimp only [Z]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Real.rpow_two, sq_abs]
      · have hnmem : ω ∉ {ω | |netInc k A B 0 ω| ≤ x} := hle
        dsimp only [Z]
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem, Real.rpow_two]
        norm_num
    have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hZ_nn) hZ_meas.aemeasurable two_pos
    have hZ_le_x : ∀ ω, Z ω ≤ x := fun ω => by
      dsimp only [Z]
      by_cases hle : |netInc k A B 0 ω| ≤ x
      · rwa [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ x} from hle)]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ x} from hle)]; exact hx_pos.le
    have hanti_Z : Antitone (fun t : ℝ => μ {ω | t < Z ω}) := fun a b hab =>
      measure_mono fun ω h => lt_of_le_of_lt hab h
    -- Split (0, ∞) = (0, x_cut] ∪ (x_cut, x] ∪ (x, ∞)!
    have hlint_V : ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ (2 : ℝ)) ∂μ ≤
        ENNReal.ofReal ((1 + 4 / (C₁ * (2 - α - ζ))) * x ^ 2 * tail μ (B 0) x) := by
      rw [hlayer]
      have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun ht => if h : t ≤ x then Or.inl ⟨ht, h⟩ else Or.inr (lt_of_not_ge h),
          fun h => h.elim And.left (lt_trans hx_pos)⟩
      have hdisj1 : Disjoint (Set.Ioc 0 x) (Set.Ioi x) := by
        rw [Set.disjoint_left]; intro t h1 h2; exact not_le_of_gt h2 h1.2
      rw [hsplit1, lintegral_union measurableSet_Ioi hdisj1]
      have hzero_hi : ∫⁻ t in Set.Ioi x, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) = 0 := by
        refine (lintegral_eq_zero_iff' ?_).mpr ?_
        · exact (hanti_Z.measurable.mul (by fun_prop)).aemeasurable
        · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
            have hemp : {ω | t < Z ω} = ∅ := by
              ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
              exact (hZ_le_x ω).trans (Set.mem_Ioi.mp ht).le
            simp [hemp]
      rw [hzero_hi, add_zero]
      -- Split (0, x] = (0, x_cut] ∪ (x_cut, x]!
      have hsplit2 : Set.Ioc 0 x = Set.Ioc 0 x_cut ∪ Set.Ioc x_cut x :=
        (Set.Ioc_union_Ioc_eq_Ioc hx_cut_pos.le hx_ge).symm
      have hdisj2 : Disjoint (Set.Ioc 0 x_cut) (Set.Ioc x_cut x) := by
        rw [Set.disjoint_left]; intro t h1 h2; exact not_lt_of_ge h1.2 h2.1
      rw [hsplit2, lintegral_union measurableSet_Ioc hdisj2]
      have hpart1 : ENNReal.ofReal 2 * ∫⁻ t in Set.Ioc 0 x_cut,
          μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) ≤ ENNReal.ofReal (x_cut ^ 2) := by
        have hle1 : ∫⁻ t in Set.Ioc 0 x_cut, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) ≤
            ∫⁻ t in Set.Ioc 0 x_cut, ENNReal.ofReal t := by
          refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t _ => ?_)
          have h1 : μ {ω | t < Z ω} ≤ 1 := prob_le_one
          have h2 : t ^ ((2 : ℝ) - 1) = t := by norm_num
          rw [h2]
          calc μ {ω | t < Z ω} * ENNReal.ofReal t ≤ 1 * ENNReal.ofReal t := mul_le_mul_left h1 _
            _ = ENNReal.ofReal t := one_mul _
        refine (mul_le_mul_right hle1 _).trans ?_
        have hint1 : IntegrableOn (fun t : ℝ => t) (Set.Ioc 0 x_cut) volume :=
          continuous_id.integrableOn_Ioc
        rw [← ofReal_integral_eq_lintegral_ofReal hint1
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ht.1.le)]
        rw [← intervalIntegral.integral_of_le hx_cut_pos.le, integral_id, zero_pow two_ne_zero, sub_zero,
          ← ENNReal.ofReal_mul (by norm_num)]
        have : 2 * (x_cut ^ 2 / 2) = x_cut ^ 2 := by ring
        rw [this]
      have hpart2 : ENNReal.ofReal 2 * ∫⁻ t in Set.Ioc x_cut x,
          μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) ≤
          ENNReal.ofReal (4 / (C₁ * (2 - α - ζ)) * x ^ 2 * tail μ (B 0) x) := by
        have h2az : 0 < 2 - α - ζ := by dsimp only [ζ]; linarith
        have hle2 : ∫⁻ t in Set.Ioc x_cut x, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) ≤
            ENNReal.ofReal (2 / C₁ * tail μ (B 0) x * x ^ (α + ζ)) *
              ∫⁻ t in Set.Ioc 0 x, ENNReal.ofReal (t ^ (1 - α - ζ)) := by
          have hsub_int : ∫⁻ t in Set.Ioc x_cut x, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) ≤
              ∫⁻ t in Set.Ioc x_cut x,
                ENNReal.ofReal (2 / C₁ * tail μ (B 0) x * x ^ (α + ζ)) * ENNReal.ofReal (t ^ (1 - α - ζ)) := by
            refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
            have ht_pos : 0 < t := lt_trans hx_cut_pos ht.1
            have ht_ge0 : x₀ ≤ t := ((le_max_left _ _).trans ht.1.le)
            have ht_ge1 : x₁ ≤ t := (((le_max_left _ _).trans (le_max_right _ _)).trans ht.1.le)
            have hFt_pos : 0 < tail μ (B 0) t := lt_of_lt_of_le hFx (tail_antitone μ (B 0) ht.2)
            have hu : 1 ≤ x / t := (one_le_div ht_pos).mpr ht.2
            have hpot1 := (hpot t ht_ge0 (x / t) hu).1
            rw [div_mul_cancel₀ _ ht_pos.ne'] at hpot1
            have hFt_le : tail μ (B 0) t ≤ (1 / C₁) * tail μ (B 0) x * (x / t) ^ (α + ζ) := by
              have h1 : C₁ * (x / t) ^ (-α - ζ) * tail μ (B 0) t ≤ tail μ (B 0) x :=
                (le_div_iff₀ hFt_pos).mp hpot1
              have hinv : (x / t) ^ (-α - ζ) * (x / t) ^ (α + ζ) = 1 := by
                rw [← Real.rpow_add (div_pos hx_pos ht_pos), show (-α - ζ) + (α + ζ) = 0 by ring, Real.rpow_zero]
              have hpos_r : 0 < (x / t) ^ (α + ζ) := Real.rpow_pos_of_pos (div_pos hx_pos ht_pos) _
              have h2 := mul_le_mul_of_nonneg_right h1 hpos_r.le
              have h3 : C₁ * tail μ (B 0) t ≤ tail μ (B 0) x * (x / t) ^ (α + ζ) := by
                calc C₁ * tail μ (B 0) t
                    = C₁ * ((x / t) ^ (-α - ζ) * (x / t) ^ (α + ζ)) * tail μ (B 0) t := by rw [hinv, mul_one]
                  _ = C₁ * (x / t) ^ (-α - ζ) * tail μ (B 0) t * (x / t) ^ (α + ζ) := by ring
                  _ ≤ tail μ (B 0) x * (x / t) ^ (α + ζ) := h2
              have h4 := div_le_div_of_nonneg_right h3 hC₁.le
              rw [mul_div_cancel_left₀ _ hC₁.ne'] at h4
              calc tail μ (B 0) t ≤ tail μ (B 0) x * (x / t) ^ (α + ζ) / C₁ := h4
                _ = (1 / C₁) * tail μ (B 0) x * (x / t) ^ (α + ζ) := by ring
            have hmeas_le : μ {ω | t < Z ω} ≤ ENNReal.ofReal (2 * tail μ (B 0) t) := by
              have hsub_t : {ω | t < Z ω} ⊆ {ω | t < |netInc k A B 0 ω|} := fun ω hω => by
                dsimp only [Z, Set.mem_setOf_eq] at hω ⊢
                by_cases hle : |netInc k A B 0 ω| ≤ x
                · rwa [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ x} from hle)] at hω
                · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ x} from hle)] at hω; linarith
              refine (measure_mono hsub_t).trans ?_
              rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
              exact ENNReal.ofReal_le_ofReal (hx₁ t ht_ge1)
            refine (mul_le_mul_left hmeas_le _).trans ?_
            rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrpow : (x / t) ^ (α + ζ) * t = x ^ (α + ζ) * t ^ (1 - α - ζ) := by
              rw [Real.div_rpow hx_pos.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, mul_assoc]
              congr 1
              calc t ^ (-(α + ζ)) * t = t ^ (-(α + ζ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = t ^ (-(α + ζ) + 1) := (Real.rpow_add ht_pos _ _).symm
                _ = t ^ (1 - α - ζ) := by congr 1; ring
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFt_le (by norm_num : (0 : ℝ) ≤ 2)) ht_pos.le
            calc 2 * tail μ (B 0) t * t
                ≤ 2 * ((1 / C₁) * tail μ (B 0) x * (x / t) ^ (α + ζ)) * t := h2
              _ = 2 / C₁ * tail μ (B 0) x * ((x / t) ^ (α + ζ) * t) := by ring
              _ = 2 / C₁ * tail μ (B 0) x * (x ^ (α + ζ) * t ^ (1 - α - ζ)) := by rw [hrpow]
              _ = 2 / C₁ * tail μ (B 0) x * x ^ (α + ζ) * t ^ (1 - α - ζ) := by ring
          refine hsub_int.trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (lintegral_mono_set (Set.Ioc_subset_Ioc_left hx_cut_pos.le)) _
        refine (mul_le_mul_right hle2 _).trans ?_
        have hexp_gt : -1 < 1 - α - ζ := by dsimp only [ζ]; linarith
        have hint_r : IntegrableOn (fun t : ℝ => t ^ (1 - α - ζ)) (Set.Ioc 0 x) volume :=
          (intervalIntegral.intervalIntegrable_rpow' hexp_gt).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_r
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _),
          ← intervalIntegral.integral_of_le hx_pos.le, integral_rpow (Or.inl hexp_gt),
          Real.zero_rpow (by linarith), sub_zero,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hpow_comb : x ^ (α + ζ) * x ^ (1 - α - ζ + 1) = x ^ 2 := by
          rw [← Real.rpow_add hx_pos, show (α + ζ) + (1 - α - ζ + 1) = (2 : ℕ) by ring, Real.rpow_natCast]
        have hden : 1 - α - ζ + 1 = 2 - α - ζ := by ring
        calc 2 * (2 / C₁ * tail μ (B 0) x * x ^ (α + ζ) * (x ^ (1 - α - ζ + 1) / (1 - α - ζ + 1)))
            = 4 / (C₁ * (2 - α - ζ)) * (x ^ (α + ζ) * x ^ (1 - α - ζ + 1)) * tail μ (B 0) x := by
              rw [hden]; field_simp; ring
          _ = 4 / (C₁ * (2 - α - ζ)) * x ^ 2 * tail μ (B 0) x := by rw [hpow_comb]
      rw [mul_add]
      have h2az : 0 < 2 - α - ζ := by dsimp only [ζ]; linarith
      calc (ENNReal.ofReal 2 * ∫⁻ t in Set.Ioc 0 x_cut,
              μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1))) +
            (ENNReal.ofReal 2 * ∫⁻ t in Set.Ioc x_cut x,
              μ {ω | t < Z ω} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)))
          ≤ ENNReal.ofReal (x_cut ^ 2) + ENNReal.ofReal (4 / (C₁ * (2 - α - ζ)) * x ^ 2 * tail μ (B 0) x) :=
            add_le_add hpart1 hpart2
        _ ≤ ENNReal.ofReal (x ^ 2 * tail μ (B 0) x) +
            ENNReal.ofReal (4 / (C₁ * (2 - α - ζ)) * x ^ 2 * tail μ (B 0) x) :=
            add_le_add (ENNReal.ofReal_le_ofReal hx2F) le_rfl
        _ = ENNReal.ofReal ((1 + 4 / (C₁ * (2 - α - ζ))) * x ^ 2 * tail μ (B 0) x) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hV_le : V μ (A 0) (B 0) (k : ℝ) x ≤ (1 + 4 / (C₁ * (2 - α - ζ))) * x ^ 2 * tail μ (B 0) x := by
      have h2az : 0 < 2 - α - ζ := by dsimp only [ζ]; linarith
      rw [hV_eq_Z2, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Real.rpow_nonneg (hZ_nn ω) _)
        (hZ_meas.pow_const _).aestronglyMeasurable]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_V
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hpw := hpointwise x hx_pos ξ hξ hξ1
    nlinarith [sq_nonneg x]
  · -- Case α ≥ 2: critTime = x^2 / V(x), V_pos_eventually + V_x_sq_F_littleO + net_abs_tail_equiv!
    have hα_ge : 2 ≤ α := not_lt.mp hα2
    have hV_pos := V_pos_eventually hk hα hQ hF hlight
    have hVo := V_x_sq_F_littleO hk hα_ge hQ hF hlight
    have habs_ev : ∀ᶠ x in atTop, μ.real {ω | x < |netInc k A B 0 ω|} ≤ 2 * tail μ (B 0) x := by
      have h1 := (net_abs_tail_equiv hk hα hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
      filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
      exact ((div_lt_iff₀ hFx).mp hx).le
    have hVo_le : ∀ᶠ x in atTop, x ^ 2 * tail μ (B 0) x ≤ (1 / 2) * V μ (A 0) (B 0) (k : ℝ) x := by
      have h1 := hVo.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [h1, hV_pos] with x hx hVx
      exact ((div_lt_iff₀ hVx).mp hx).le
    refine ⟨2, two_pos, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hV_pos, habs_ev, hVo_le] with x hx_pos hVx habs hVbd
    have hT_eq : critTime μ A B α k x = x ^ 2 / V μ (A 0) (B 0) (k : ℝ) x := by
      unfold critTime T; rw [if_neg hα2]
    refine ⟨by rw [hT_eq]; positivity, ?_, fun ξ hξ hξ1 => ?_⟩
    · rw [hT_eq, div_mul_eq_mul_div, div_le_iff₀ hVx]; linarith
    · rw [hT_eq, show (2 : ℝ) * x ^ 2 / (x ^ 2 / V μ (A 0) (B 0) (k : ℝ) x) =
          2 * V μ (A 0) (B 0) (k : ℝ) x by field_simp]
      have hpw := hpointwise x hx_pos ξ hξ hξ1
      nlinarith [sq_nonneg x]

end TruncatedMoments

section SmallServicePowerBound

/-- Grouping independent `(A (idx r), B (idx r))` pairs into an `iIndepFun` family. -/
lemma queueInput_iIndepFun_pairs {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] {A B : ℤ → Ω → ℝ} {ρ : ℝ}
    (hQ : QueueInput μ A B ρ) {idx : ι → ℤ} (hidx : Function.Injective idx) :
    iIndepFun (fun r ω => (A (idx r) ω, B (idx r) ω)) μ := by
  let pairs : ι → Ω → ℝ × ℝ := fun r ω => (A (idx r) ω, B (idx r) ω)
  have hpairs_meas : ∀ r, Measurable (pairs r) := fun r =>
    (hQ.measurableA (idx r)).prodMk (hQ.measurableB (idx r))
  have hmeas_all : ∀ z : ℤ ⊕ ℤ, Measurable (Sum.elim A B z) := fun z => by
    cases z with | inl i => exact hQ.measurableA i | inr i => exact hQ.measurableB i
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r s hrs ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hrs]
    let T₁ : Finset (ℤ ⊕ ℤ) := {Sum.inl (idx r), Sum.inr (idx r)}
    let T₂ : Finset (ℤ ⊕ ℤ) := s.biUnion fun q => {Sum.inl (idx q), Sum.inr (idx q)}
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hz1
      simp only [T₂, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with ⟨q, hqs, hzq⟩
      rcases hz1 with rfl | rfl <;> rcases hzq with h | h <;> simp at h
      · exact hrs (hidx h ▸ hqs)
      · exact hrs (hidx h ▸ hqs)
    have hind := hQ.independent.indepFun_finset T₁ T₂ hdisj hmeas_all
    let φ₁ : (T₁ → ℝ) → ℝ × ℝ := fun v =>
      (v ⟨Sum.inl (idx r), by simp [T₁]⟩, v ⟨Sum.inr (idx r), by simp [T₁]⟩)
    let φ₂ : (T₂ → ℝ) → (s → ℝ × ℝ) := fun v q =>
      (v ⟨Sum.inl (idx q.1), Finset.mem_biUnion.mpr ⟨q.1, q.2, by simp⟩⟩,
       v ⟨Sum.inr (idx q.1), Finset.mem_biUnion.mpr ⟨q.1, q.2, by simp⟩⟩)
    have hφ₁_m : Measurable φ₁ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hφ₂_m : Measurable φ₂ := measurable_pi_lambda _ fun q =>
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hind_comp := hind.comp hφ₁_m hφ₂_m
    let U₂ : Set (s → ℝ × ℝ) := Set.univ.pi fun q => sets q.1
    have hU₂_m : MeasurableSet U₂ :=
      MeasurableSet.univ_pi fun q => hsets q.1 (Finset.mem_insert_of_mem q.2)
    have hpre1 : (φ₁ ∘ fun ω (z : T₁) => Sum.elim A B z.1 ω) ⁻¹' sets r = pairs r ⁻¹' sets r := rfl
    have hpre2 : (φ₂ ∘ fun ω (z : T₂) => Sum.elim A B z.1 ω) ⁻¹' U₂ = ⋂ q ∈ s, pairs q ⁻¹' sets q := by
      ext ω; simp [U₂, φ₂, pairs]
    have hmul := hind_comp.measure_inter_preimage_eq_mul (sets r) U₂ (hsets r (Finset.mem_insert_self r s)) hU₂_m
    rw [hpre1, hpre2] at hmul
    rw [hmul, ih (fun q hq => hsets q (Finset.mem_insert_of_mem hq))]

private lemma length_mul_headD_le_sum : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (l.length : ℝ) * l.headD 0 ≤ l.sum := by
  intro l hl
  cases l with
  | nil => simp
  | cons a tl =>
    simp only [List.length_cons, List.headD_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have htl : (tl.length : ℝ) * a ≤ tl.sum := by
      have hge := (List.pairwise_cons.mp hl).1
      clear hl
      induction tl with
      | nil => simp
      | cons b bs ih =>
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        have hb : a ≤ b := hge b (List.mem_cons_self)
        have hbs := ih (fun y hy => hge y (List.mem_cons_of_mem b hy))
        linarith
    linarith

set_option maxHeartbeats 400000 in
/-- Small-service exponential martingale bound (`paper/critical.tex`, Subsection 2.1):
    for fixed `h > 0` and `q > 0`, choosing `ξ > 0` small enough, the event that
    `critWait k (n - 1) > h x` while all services are `≤ ξ x` has probability `≤ C (n / T(x)) ^ q`
    uniformly for `1 ≤ n ≤ T(x)`. -/
theorem small_service_power_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α h q : ℝ}
    (hk : 0 < k) (hα : 1 < α) (hh : 0 < h) (hq : 0 < q)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ ξ₀ > 0, ξ₀ < 1 ∧ ∃ C > 0, ∀ᶠ x in atTop,
      ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ critTime μ A B α k x →
          μ.real ({ω | h * x < critWait k (n - 1) A B ω} ∩
                  {ω | ∀ j < n - 1, B (j : ℤ) ω ≤ ξ * x}) ≤
            C * ((n : ℝ) / critTime μ A B α k x) ^ q := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C_m, hC_m, hev_m⟩ := truncated_net_mean_le hk hα hQ hF hlight
  obtain ⟨C_V, hC_V, hev_V⟩ := truncated_net_sq_le hk hα hQ hF hlight
  set L : ℝ := max 1 (2 * q / ((k : ℝ) * h))
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hLkh : q ≤ L * (k : ℝ) * h / 2 := by
    have h1 : 2 * q / ((k : ℝ) * h) ≤ L := le_max_right _ _
    have h2 := (div_le_iff₀ (mul_pos hk_pos hh)).mp h1
    linarith
  set ξ₀ : ℝ := min (1 / 2) (min (1 / (2 * L)) (h / 4))
  have hξ₀_pos : 0 < ξ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hξ₀_lt1 : ξ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set C_exp : ℝ := 2 * C_m * L + 8 * C_V * L ^ 2
  set C_tot : ℝ := max (2 ^ q) (Real.exp C_exp)
  have hC_tot : 0 < C_tot := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos q) (le_max_left _ _)
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 := ae_iff.mp hAB_nn
  refine ⟨ξ₀, hξ₀_pos, hξ₀_lt1, C_tot, hC_tot, ?_⟩
  filter_upwards [hev_m, hev_V, eventually_gt_atTop (0 : ℝ)] with x hmean ⟨hT_pos, hTF, hsq⟩ hx_pos ξ hξ_pos hξ_le n hn1 hnT
  have hξ_lt1 : ξ < 1 := lt_of_le_of_lt hξ_le hξ₀_lt1
  have hLξ : L * ξ ≤ 1 / 2 := by
    have h1 : ξ ≤ 1 / (2 * L) := hξ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hL_pos.le
    have h3 : L * (1 / (2 * L)) = 1 / 2 := by field_simp
    linarith
  have hkξ : ((k - 1 : ℕ) : ℝ) * ξ < (k : ℝ) * h / 2 := by
    have h1 : ξ ≤ h / 4 := hξ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  set T_x : ℝ := critTime μ A B α k x
  set a : ℝ := (n : ℝ) / T_x
  have ha_pos : 0 < a := div_pos (by exact_mod_cast hn1) hT_pos
  have ha_le1 : a ≤ 1 := (div_le_one hT_pos).mpr hnT
  -- Trivial case: a ≥ 1 / 2 (then 1 ≤ 2^q * a^q ≤ C_tot * a^q)!
  by_cases ha_half : 1 / 2 ≤ a
  · have h1 : (1 : ℝ) ≤ 2 ^ q * a ^ q := by
      rw [← Real.mul_rpow two_pos.le ha_pos.le]
      exact Real.one_le_rpow (by linarith) hq.le
    calc μ.real _ ≤ 1 := measureReal_le_one
      _ ≤ 2 ^ q * a ^ q := h1
      _ ≤ C_tot * a ^ q := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha_pos.le q)
  · -- Main case: 0 < a < 1 / 2, so θ = L * x⁻¹ * log (1 / a) > 0 strictly!
    have ha_lt : a < 1 / 2 := not_le.mp ha_half
    have hlog_pos : 0 < Real.log (1 / a) := Real.log_pos ((one_lt_div ha_pos).mpr (by linarith))
    set θ : ℝ := L * x⁻¹ * Real.log (1 / a)
    have hθ_pos : 0 < θ := by positivity
    set N : ℕ := n - 1
    have hN_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    -- Bound MGF E[exp (θ * Y_0)] ≤ exp (C_exp / n)!
    let Y : ℤ → Ω → ℝ := truncNetInc k A B ξ x
    have hY_meas : ∀ i, Measurable (Y i) := fun i =>
      measurable_truncNetInc hQ.measurableA hQ.measurableB ξ x i
    have hY_le : ∀ i ω, Y i ω ≤ ξ * x := fun i ω =>
      max_le (by nlinarith) (min_le_right _ _)
    have hY_ge : ∀ i ω, -x ≤ Y i ω := fun i ω => le_max_left _ _
    have hY_int : Integrable (Y 0) μ := by
      refine Integrable.mono' (integrable_const x) (hY_meas 0).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hY_ge 0 ω, (hY_le 0 ω).trans (by nlinarith)⟩
    have hY2_int : Integrable (fun ω => (Y 0 ω) ^ 2) μ := by
      refine Integrable.mono' (integrable_const (x ^ 2)) ((hY_meas 0).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_le]; exact ⟨hY_ge 0 ω, (hY_le 0 ω).trans (by nlinarith)⟩
    have hexp_int : ∀ i, Integrable (fun ω => Real.exp (θ * Y i ω)) μ := fun i => by
      refine Integrable.mono' (integrable_const (Real.exp (θ * (ξ * x))))
        ((hY_meas i).const_mul θ |>.exp).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hY_le i ω) hθ_pos.le)
    set M_mgf : ℝ := ∫ ω, Real.exp (θ * Y 0 ω) ∂μ
    have hM_pos : 0 < M_mgf := by
      have hlo : Real.exp (θ * (-x)) ≤ M_mgf := by
        calc Real.exp (θ * (-x)) = ∫ _ : Ω, Real.exp (θ * (-x)) ∂μ := by simp
          _ ≤ ∫ ω, Real.exp (θ * Y 0 ω) ∂μ :=
              integral_mono (integrable_const _) (hexp_int 0) fun ω =>
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hY_ge 0 ω) hθ_pos.le)
      exact lt_of_lt_of_le (Real.exp_pos _) hlo
    have hM_le : M_mgf ≤ Real.exp (θ * (C_m * x * tail μ (B 0) x) +
        θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x)) := by
      have hpw : ∀ ω, Real.exp (θ * Y 0 ω) ≤
          1 + θ * Y 0 ω + (θ ^ 2 / 2 * Real.exp (θ * ξ * x)) * (Y 0 ω) ^ 2 := fun ω => by
        have h1 := exp_le_one_add_add_half_sq_mul_exp (z := θ * Y 0 ω) (M := θ * ξ * x)
          (by nlinarith [hY_le 0 ω]) (by positivity)
        have h2 : (θ * Y 0 ω) ^ 2 / 2 * Real.exp (θ * ξ * x) =
            (θ ^ 2 / 2 * Real.exp (θ * ξ * x)) * (Y 0 ω) ^ 2 := by ring
        linarith
      have hint_12 : Integrable (fun ω => 1 + θ * Y 0 ω) μ :=
        (integrable_const (1 : ℝ)).add (hY_int.const_mul θ)
      have hint_rhs : Integrable (fun ω => 1 + θ * Y 0 ω + (θ ^ 2 / 2 * Real.exp (θ * ξ * x)) * (Y 0 ω) ^ 2) μ :=
        hint_12.add (hY2_int.const_mul _)
      have hstep := integral_mono (hexp_int 0) hint_rhs hpw
      rw [integral_add hint_12 (hY2_int.const_mul _),
        integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul θ),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hstep
      have hmean_bd := hmean ξ hξ_pos
      have hsq_bd := hsq ξ hξ_pos hξ_lt1.le
      have hlin : M_mgf ≤ 1 + (θ * (C_m * x * tail μ (B 0) x) +
          θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x)) := by
        have h1 : θ * (∫ ω, Y 0 ω ∂μ) ≤ θ * (C_m * x * tail μ (B 0) x) :=
          mul_le_mul_of_nonneg_left hmean_bd hθ_pos.le
        have h2 : (θ ^ 2 / 2 * Real.exp (θ * ξ * x)) * (∫ ω, (Y 0 ω) ^ 2 ∂μ) ≤
            (θ ^ 2 / 2 * Real.exp (θ * ξ * x)) * (C_V * x ^ 2 / T_x) :=
          mul_le_mul_of_nonneg_left hsq_bd (by positivity)
        linarith
      have hadd_exp := Real.add_one_le_exp
        (θ * (C_m * x * tail μ (B 0) x) + θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x))
      exact hlin.trans (by linarith)
    -- Bound M_mgf ^ j ≤ exp C_exp for every j ≤ N!
    have hM_pow_le : ∀ j ≤ N, M_mgf ^ j ≤ Real.exp C_exp := by
      intro j hj
      have hj_le_n : (j : ℝ) ≤ (n : ℝ) := (Nat.cast_le.mpr hj).trans hN_le_n
      have hexp_j : M_mgf ^ j ≤ Real.exp ((j : ℝ) * (θ * (C_m * x * tail μ (B 0) x) +
          θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x))) := by
        have h1 := pow_le_pow_left₀ hM_pos.le hM_le j
        rwa [← Real.exp_nat_mul] at h1
      refine hexp_j.trans (Real.exp_le_exp.mpr ?_)
      have hterm1 : (j : ℝ) * (θ * (C_m * x * tail μ (B 0) x)) ≤ 2 * C_m * L := by
        have hF_nn : 0 ≤ tail μ (B 0) x := tail_nonneg _ _ _
        have h1 : (j : ℝ) * (θ * (C_m * x * tail μ (B 0) x)) ≤
            (n : ℝ) * (θ * (C_m * x * tail μ (B 0) x)) :=
          mul_le_mul_of_nonneg_right hj_le_n (by positivity)
        have hn_eq : (n : ℝ) = a * T_x := by dsimp only [a]; field_simp
        have hθx : θ * x = L * Real.log (1 / a) := by dsimp only [θ]; field_simp
        have h2 : (n : ℝ) * (θ * (C_m * x * tail μ (B 0) x)) =
            C_m * L * (T_x * tail μ (B 0) x) * (a * Real.log (1 / a)) := by
          rw [hn_eq]
          calc a * T_x * (θ * (C_m * x * tail μ (B 0) x))
              = C_m * (θ * x) * (T_x * tail μ (B 0) x) * a := by ring
            _ = C_m * (L * Real.log (1 / a)) * (T_x * tail μ (B 0) x) * a := by rw [hθx]
            _ = C_m * L * (T_x * tail μ (B 0) x) * (a * Real.log (1 / a)) := by ring
        rw [h2] at h1
        have h3 : T_x * tail μ (B 0) x ≤ 2 := hTF
        have h4 : a * Real.log (1 / a) ≤ 1 := mul_log_inv_le ha_pos ha_le1
        have h5 : 0 ≤ a * Real.log (1 / a) := mul_nonneg ha_pos.le hlog_pos.le
        have h6 : 0 ≤ T_x * tail μ (B 0) x := mul_nonneg hT_pos.le hF_nn
        have hprod1 : (T_x * tail μ (B 0) x) * (a * Real.log (1 / a)) ≤ 2 := by nlinarith
        have h7 : C_m * L * ((T_x * tail μ (B 0) x) * (a * Real.log (1 / a))) ≤ C_m * L * 2 :=
          mul_le_mul_of_nonneg_left hprod1 (mul_pos hC_m hL_pos).le
        linarith
      have hterm2 : (j : ℝ) * (θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x)) ≤
          8 * C_V * L ^ 2 := by
        have h1 : (j : ℝ) * (θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x)) ≤
            (n : ℝ) * (θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x)) :=
          mul_le_mul_of_nonneg_right hj_le_n (by positivity)
        have hθx : θ * x = L * Real.log (1 / a) := by dsimp only [θ]; field_simp
        have hexp_θ : Real.exp (θ * ξ * x) = a ^ (-(L * ξ)) := by
          have harg : θ * ξ * x = Real.log (1 / a) * (L * ξ) := by
            calc θ * ξ * x = (θ * x) * ξ := by ring
              _ = L * Real.log (1 / a) * ξ := by rw [hθx]
              _ = Real.log (1 / a) * (L * ξ) := by ring
          rw [harg, Real.exp_mul, Real.exp_log (div_pos one_pos ha_pos), one_div,
            Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le]
        have hn_eq : (n : ℝ) = a * T_x := by dsimp only [a]; field_simp
        have ha_pow : a * a ^ (-(L * ξ)) = a ^ (1 - L * ξ) := by
          calc a * a ^ (-(L * ξ)) = a ^ (1 : ℝ) * a ^ (-(L * ξ)) := by rw [Real.rpow_one]
            _ = a ^ (1 + -(L * ξ)) := (Real.rpow_add ha_pos _ _).symm
            _ = a ^ (1 - L * ξ) := by ring_nf
        have h2 : (n : ℝ) * (θ ^ 2 / 2 * Real.exp (θ * ξ * x) * (C_V * x ^ 2 / T_x)) =
            (C_V * L ^ 2 / 2) * (a ^ (1 - L * ξ) * (Real.log (1 / a)) ^ 2) := by
          rw [hexp_θ, hn_eq]
          have hdivT : a * T_x / T_x = a := mul_div_cancel_right₀ a hT_pos.ne'
          calc a * T_x * (θ ^ 2 / 2 * a ^ (-(L * ξ)) * (C_V * x ^ 2 / T_x))
              = (C_V / 2) * ((θ * x) ^ 2) * (a * T_x / T_x * a ^ (-(L * ξ))) := by ring
            _ = (C_V / 2) * ((L * Real.log (1 / a)) ^ 2) * (a * a ^ (-(L * ξ))) := by rw [hθx, hdivT]
            _ = (C_V / 2) * (L ^ 2 * (Real.log (1 / a)) ^ 2) * a ^ (1 - L * ξ) := by rw [mul_pow, ha_pow]
            _ = (C_V * L ^ 2 / 2) * (a ^ (1 - L * ξ) * (Real.log (1 / a)) ^ 2) := by ring
        rw [h2] at h1
        have ha_mono : a ^ (1 - L * ξ) ≤ a ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 (by linarith)
        have h3 := rpow_half_mul_log_inv_sq_le ha_pos ha_le1
        have h4 : a ^ (1 - L * ξ) * (Real.log (1 / a)) ^ 2 ≤ 16 :=
          (mul_le_mul_of_nonneg_right ha_mono (sq_nonneg _)).trans h3
        have h5 : (C_V * L ^ 2 / 2) * (a ^ (1 - L * ξ) * (Real.log (1 / a)) ^ 2) ≤ (C_V * L ^ 2 / 2) * 16 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith
      rw [mul_add]; dsimp only [C_exp]; linarith
    -- Define reversed martingale increments Z_r = exp(θ * Y (N - 1 - r)) / M_mgf for r : Fin N!
    let Z : Fin N → Ω → ℝ := fun r ω => Real.exp (θ * Y ((N - 1 - r.1 : ℕ) : ℤ) ω) / M_mgf
    have hZ_meas : ∀ r : Fin N, Measurable (Z r) := fun r =>
      ((hY_meas _).const_mul θ |>.exp).div_const M_mgf
    have hZ_nn : ∀ r ω, 0 ≤ Z r ω := fun r ω => div_nonneg (Real.exp_pos _).le hM_pos.le
    have hZ_int : ∀ r : Fin N, Integrable (Z r) μ := fun r => (hexp_int _).div_const M_mgf
    have hZ_ident : ∀ r : Fin N, IdentDistrib (Y ((N - 1 - r.1 : ℕ) : ℤ)) (Y 0) μ μ := fun r => by
      have hpair : IdentDistrib (fun ω => (A ((N - 1 - r.1 : ℕ) : ℤ) ω, B ((N - 1 - r.1 : ℕ) : ℤ) ω))
          (fun ω => (A 0 ω, B 0 ω)) μ μ := by
        have hind1 : IndepFun (A ((N - 1 - r.1 : ℕ) : ℤ)) (B ((N - 1 - r.1 : ℕ) : ℤ)) μ :=
          hQ.independent.indepFun (by simp : (Sum.inl ((N - 1 - r.1 : ℕ) : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr _)
        have hind0 : IndepFun (A 0) (B 0) μ :=
          hQ.independent.indepFun (by simp : (Sum.inl 0 : ℤ ⊕ ℤ) ≠ Sum.inr 0)
        have hmap1 := (indepFun_iff_map_prod_eq_prod_map_map
          (hQ.measurableA _).aemeasurable (hQ.measurableB _).aemeasurable).mp hind1
        have hmap0 := (indepFun_iff_map_prod_eq_prod_map_map
          (hQ.measurableA 0).aemeasurable (hQ.measurableB 0).aemeasurable).mp hind0
        refine ⟨((hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable,
          ((hQ.measurableA 0).prodMk (hQ.measurableB 0)).aemeasurable, ?_⟩
        rw [hmap1, hmap0, hQ.sameA _, hQ.sameB _]
      let g : ℝ × ℝ → ℝ := fun p => max (-x) (min (p.2 - (k : ℝ) * p.1) (ξ * x))
      have hg : Measurable g := measurable_const.max ((measurable_snd.sub (measurable_const.mul measurable_fst)).min measurable_const)
      exact hpair.comp hg
    have hZ_mean : ∀ r : Fin N, ∫ ω, Z r ω ∂μ = 1 := fun r => by
      dsimp only [Z]
      rw [integral_div]
      have heq : ∫ ω, Real.exp (θ * Y ((N - 1 - r.1 : ℕ) : ℤ) ω) ∂μ = M_mgf := by
        have hid := (hZ_ident r).comp (u := fun t : ℝ => Real.exp (θ * t))
          ((measurable_const.mul measurable_id).exp)
        exact hid.integral_eq
      rw [heq, div_self hM_pos.ne']
    have hZ_ind : iIndepFun Z μ := by
      have hidx_inj : Function.Injective (fun r : Fin N => ((N - 1 - r.1 : ℕ) : ℤ)) := fun r₁ r₂ heq => by
        have hnat : N - 1 - r₁.1 = N - 1 - r₂.1 := Int.ofNat.inj heq
        exact Fin.ext (by have := r₁.2; have := r₂.2; omega)
      have hpairs_ind := queueInput_iIndepFun_pairs hQ hidx_inj
      let g : ℝ × ℝ → ℝ := fun p => Real.exp (θ * max (-x) (min (p.2 - (k : ℝ) * p.1) (ξ * x))) / M_mgf
      have hg : Measurable g :=
        ((measurable_const.max ((measurable_snd.sub (measurable_const.mul measurable_fst)).min measurable_const)).const_mul θ |>.exp).div_const M_mgf
      exact hpairs_ind.comp (fun _ => g) (fun _ => hg)
    -- Apply iid_prod_max_le with lam = exp(θ * k * h * x / 2) / exp C_exp!
    set lam : ℝ := Real.exp (θ * ((k : ℝ) * h * x / 2)) / Real.exp C_exp
    have hlam_pos : 0 < lam := by positivity
    have hdoob := iid_prod_max_le hZ_meas hZ_nn hZ_int hZ_mean hZ_ind hlam_pos
    -- Deterministic inclusion: on {D_N > h x} ∩ {∀ j < N, B j ≤ ξ x} ∩ {A, B ≥ 0}, ∃ j, lam ≤ ∏_{r < j} Z r!
    have hsub : ({ω | h * x < critWait k N A B ω} ∩ {ω | ∀ j < N, B (j : ℤ) ω ≤ ξ * x}) ⊆
        {ω | ∃ j : Fin (N + 1), lam ≤ ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < j.1), Z r ω} ∪
        {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := by
      rintro ω ⟨hwait, hsmallB⟩
      by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
      · left
        have hvec_sorted : (critVec k N A B ω).Pairwise (· ≤ ·) :=
          runFrom_sorted _ _ _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) N
        have hvec_len : (critVec k N A B ω).length = k :=
          (runFrom_length _ _ _ N).trans (List.length_replicate)
        have hsum_ge : (k : ℝ) * (h * x) < (critVec k N A B ω).sum := by
          have h1 := length_mul_headD_le_sum (critVec k N A B ω) hvec_sorted
          rw [hvec_len] at h1
          have h2 : (k : ℝ) * (h * x) < (k : ℝ) * critWait k N A B ω :=
            mul_lt_mul_of_pos_left hwait hk_pos
          exact h2.trans_le h1
        have hsum_le : (critVec k N A B ω).sum ≤
            maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) N +
              ((k - 1 : ℕ) : ℝ) * maxService (fun j => B (j : ℤ) ω) N :=
          runFrom_empty_sum_le_maxSuffix_add
            (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) k hk (fun _ => hnn.1 _) (fun _ => hnn.2 _) N
        have hmaxB : maxService (fun j => B (j : ℤ) ω) N ≤ ξ * x := by
          have hbd : ∀ t ≤ N, maxService (fun j => B (j : ℤ) ω) t ≤ ξ * x := by
            intro t; induction t with
            | zero => intro _; simp [maxService]; positivity
            | succ t iht => intro ht; exact max_le (iht (by omega)) (hsmallB t (by omega))
          exact hbd N le_rfl
        have hsuf_gt : (k : ℝ) * h * x / 2 < maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) N := by
          have h1 : ((k - 1 : ℕ) : ℝ) * maxService (fun j => B (j : ℤ) ω) N ≤ ((k - 1 : ℕ) : ℝ) * (ξ * x) :=
            mul_le_mul_of_nonneg_left hmaxB (Nat.cast_nonneg _)
          have h2 : ((k - 1 : ℕ) : ℝ) * ξ * x < (k : ℝ) * h / 2 * x :=
            mul_lt_mul_of_pos_right hkξ hx_pos
          linarith
        -- Extract achieving j₀ ≤ N in maxSuffix!
        have hex_j : ∃ j₀ ∈ Finset.range (N + 1),
            (k : ℝ) * h * x / 2 < suffixSum k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) j₀ N := by
          by_contra hno; push Not at hno
          have hle_sup : maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) N ≤ (k : ℝ) * h * x / 2 := by
            unfold maxSuffix
            exact Finset.sup'_le _ _ hno
          linarith
        rcases hex_j with ⟨j₀, hj₀_mem, hj₀_gt⟩
        have hj₀_le : j₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)
        let j : Fin (N + 1) := ⟨N - j₀, by omega⟩
        refine ⟨j, ?_⟩
        -- Rewrite ∏_{r < j} Z r ω = exp(θ * ∑_{i ∈ Ico j₀ N} Y i ω) / M_mgf ^ j.1!
        have hprod_eq : (∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < j.1), Z r ω) =
            Real.exp (θ * ∑ i ∈ Finset.Ico j₀ N, Y (i : ℤ) ω) / M_mgf ^ j.1 := by
          have hcard : (Finset.univ.filter (fun r : Fin N => r.1 < j.1)).card = j.1 := by
            have hbi : Finset.univ.filter (fun r : Fin N => r.1 < j.1) =
                (Finset.range j.1).attach.image (fun r => ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
              exact ⟨fun hr => ⟨r.1, hr, Fin.ext rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
            rw [hbi, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          dsimp only [Z]
          rw [Finset.prod_div_distrib, Finset.prod_const, hcard, ← Real.exp_sum, ← Finset.mul_sum]
          congr 2; congr 1
          have hN_pos : 0 < N := by
            by_contra hN0
            have hN_eq : N = 0 := by omega
            rw [hN_eq] at hj₀_le hj₀_gt
            have hj0_eq : j₀ = 0 := by omega
            rw [hj0_eq] at hj₀_gt
            simp [suffixSum] at hj₀_gt
            have : (0 : ℝ) < (k : ℝ) * h * x / 2 := by positivity
            linarith
          refine Finset.sum_nbij' (fun r : Fin N => N - 1 - r.1)
            (fun i : ℕ => if hi : i < N then ⟨N - 1 - i, by omega⟩ else ⟨0, hN_pos⟩) ?_ ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_Ico]; dsimp only [j] at hr; omega
          · intro i hi; simp only [Finset.mem_Ico] at hi
            rw [dif_pos hi.2]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [j]; omega
          · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hrN : r.1 < N := r.2
            rw [dif_pos (by omega)]
            refine Fin.ext ?_; simp only; omega
          · intro i hi; simp only [Finset.mem_Ico] at hi
            rw [dif_pos hi.2]; simp only; omega
          · intro _ _; rfl
        -- On {∀ j < N, B j ≤ ξ x} and A ≥ 0, X i ≤ ξ x so X i ≤ Y i!
        have hX_le_Y : ∀ i ∈ Finset.Ico j₀ N, netInc k A B (i : ℤ) ω ≤ Y (i : ℤ) ω := fun i hi => by
          have hiN : i < N := (Finset.mem_Ico.mp hi).2
          have hXi_le : netInc k A B (i : ℤ) ω ≤ ξ * x := by
            unfold netInc; linarith [hsmallB i hiN, mul_nonneg hk_pos.le (hnn.1 (i : ℤ))]
          dsimp only [Y, truncNetInc]
          rw [min_eq_left hXi_le]
          exact le_max_right _ _
        have hsum_Y_gt : (k : ℝ) * h * x / 2 < ∑ i ∈ Finset.Ico j₀ N, Y (i : ℤ) ω :=
          hj₀_gt.trans_le (Finset.sum_le_sum hX_le_Y)
        rw [hprod_eq]
        dsimp only [lam]
        have hnum : Real.exp (θ * ((k : ℝ) * h * x / 2)) ≤
            Real.exp (θ * ∑ i ∈ Finset.Ico j₀ N, Y (i : ℤ) ω) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_Y_gt.le hθ_pos.le)
        have hden : M_mgf ^ j.1 ≤ Real.exp C_exp := hM_pow_le j.1 (by dsimp only [j]; omega)
        exact div_le_div₀ (Real.exp_pos _).le hnum (pow_pos hM_pos _) hden
      · right; exact hnn
    -- Convert 1 / lam = exp(C_exp) * a^(L k h / 2) ≤ C_tot * a^q!
    have hmeas_le : μ.real ({ω | h * x < critWait k N A B ω} ∩ {ω | ∀ j < N, B (j : ℤ) ω ≤ ξ * x}) ≤
        1 / lam := by
      have h1 : μ ({ω | h * x < critWait k N A B ω} ∩ {ω | ∀ j < N, B (j : ℤ) ω ≤ ξ * x}) ≤
          μ {ω | ∃ j : Fin (N + 1), lam ≤ ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 < j.1), Z r ω} := by
        calc _ ≤ μ (_ ∪ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}) := measure_mono hsub
          _ ≤ μ _ + μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := measure_union_le _ _
          _ = _ := by rw [hnull, add_zero]
      have h2 := ENNReal.toReal_mono (measure_ne_top μ _) h1
      exact h2.trans hdoob
    have hlam_inv : 1 / lam = Real.exp C_exp * a ^ (L * (k : ℝ) * h / 2) := by
      dsimp only [lam]
      rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]
      congr 1
      have hθx : θ * x = L * Real.log (1 / a) := by dsimp only [θ]; field_simp
      have harg : -(θ * ((k : ℝ) * h * x / 2)) = Real.log (1 / a) * (-(L * (k : ℝ) * h / 2)) := by
        calc -(θ * ((k : ℝ) * h * x / 2)) = -((θ * x) * ((k : ℝ) * h / 2)) := by ring
          _ = -((L * Real.log (1 / a)) * ((k : ℝ) * h / 2)) := by rw [hθx]
          _ = Real.log (1 / a) * (-(L * (k : ℝ) * h / 2)) := by ring
      rw [harg, Real.exp_mul, Real.exp_log (div_pos one_pos ha_pos), one_div,
        Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le, neg_neg]
    have ha_pow_le : a ^ (L * (k : ℝ) * h / 2) ≤ a ^ q :=
      Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 hLkh
    calc μ.real _ ≤ 1 / lam := hmeas_le
      _ = Real.exp C_exp * a ^ (L * (k : ℝ) * h / 2) := hlam_inv
      _ ≤ Real.exp C_exp * a ^ q := mul_le_mul_of_nonneg_left ha_pow_le (Real.exp_pos _).le
      _ ≤ C_tot * a ^ q := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha_pos.le q)

/-- Power bound (`paper/critical.tex`, Lemma 2.1, `\eqref{eq:power}`):
    for fixed `h > 0` and `q > 0`, for all large `x` and `1 ≤ n ≤ T(x)`,
    `P_n(h) ≤ C * n * F(x) + C * (n / T(x)) ^ q`. -/
theorem critical_power_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α h q : ℝ}
    (hk : 0 < k) (hα : 1 < α) (hh : 0 < h) (hq : 0 < q)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ x in atTop,
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ critTime μ A B α k x →
        critProb μ k n A B h x ≤
          C * (n : ℝ) * tail μ (B 0) x + C * ((n : ℝ) / critTime μ A B α k x) ^ q := by
  obtain ⟨ξ, hξ_pos, _, C_sm, hC_sm, hev_sm⟩ := small_service_power_bound hk hα hh hq hQ hF hlight
  have hrat := regularServiceTail_ratio hF hξ_pos
  have hF_le : ∀ᶠ x in atTop, tail μ (B 0) (ξ * x) ≤ (ξ ^ (-α) + 1) * tail μ (B 0) x := by
    have h1 := hrat.eventually (gt_mem_nhds (lt_add_one (ξ ^ (-α))))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    exact ((div_lt_iff₀ hFx).mp hx).le
  set C : ℝ := max (ξ ^ (-α) + 1) C_sm
  have hC : 0 < C := lt_of_lt_of_le hC_sm (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev_sm, hF_le, regularServiceTail_pos hF] with x hsm hFξ hFx n hn1 hnT
  unfold critProb
  set N : ℕ := n - 1
  have hcov : {ω | h * x < critWait k N A B ω} ⊆
      ({ω | h * x < critWait k N A B ω} ∩ {ω | ∀ j < N, B (j : ℤ) ω ≤ ξ * x}) ∪
      ⋃ j : Fin N, {ω | ξ * x < B (j.1 : ℤ) ω} := by
    intro ω hω
    by_cases hall : ∀ j < N, B (j : ℤ) ω ≤ ξ * x
    · exact Or.inl ⟨hω, hall⟩
    · right
      push Not at hall
      rcases hall with ⟨j, hjN, hgt⟩
      exact Set.mem_iUnion.mpr ⟨⟨j, hjN⟩, hgt⟩
  have hunion_le : μ.real (⋃ j : Fin N, {ω | ξ * x < B (j.1 : ℤ) ω}) ≤ (n : ℝ) * tail μ (B 0) (ξ * x) := by
    have h1 : μ (⋃ j : Fin N, {ω | ξ * x < B (j.1 : ℤ) ω}) ≤
        ∑ j : Fin N, μ {ω | ξ * x < B (j.1 : ℤ) ω} := measure_iUnion_fintype_le _ _
    have h2 : ∀ j : Fin N, μ {ω | ξ * x < B (j.1 : ℤ) ω} = ENNReal.ofReal (tail μ (B 0) (ξ * x)) := fun j => by
      have hid : IdentDistrib (B (j.1 : ℤ)) (B 0) μ μ :=
        ⟨(hQ.measurableB _).aemeasurable, (hQ.measurableB 0).aemeasurable, hQ.sameB _⟩
      have hsame := hid.measure_mem_eq (s := Set.Ioi (ξ * x)) measurableSet_Ioi
      change μ (B (j.1 : ℤ) ⁻¹' Set.Ioi (ξ * x)) = _
      rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    exact hto.trans (mul_le_mul_of_nonneg_right hNn (tail_nonneg _ _ _))
  have htot : μ.real {ω | h * x < critWait k N A B ω} ≤
      μ.real ({ω | h * x < critWait k N A B ω} ∩ {ω | ∀ j < N, B (j : ℤ) ω ≤ ξ * x}) +
      μ.real (⋃ j : Fin N, {ω | ξ * x < B (j.1 : ℤ) ω}) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
      ((measure_mono hcov).trans (measure_union_le _ _))
  have hsm_bd := hsm ξ hξ_pos le_rfl n hn1 hnT
  have hF_bd : (n : ℝ) * tail μ (B 0) (ξ * x) ≤ C * (n : ℝ) * tail μ (B 0) x := by
    have h1 : (n : ℝ) * tail μ (B 0) (ξ * x) ≤ (n : ℝ) * ((ξ ^ (-α) + 1) * tail μ (B 0) x) :=
      mul_le_mul_of_nonneg_left hFξ (Nat.cast_nonneg n)
    have h2 : (ξ ^ (-α) + 1) ≤ C := le_max_left _ _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hFx.le]
  have hT_nonneg : 0 ≤ (n : ℝ) / critTime μ A B α k x := by
    have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hT_pos : 0 < critTime μ A B α k x := lt_of_lt_of_le h1 hnT
    exact div_nonneg h1.le hT_pos.le
  have hC_bd : C_sm * ((n : ℝ) / critTime μ A B α k x) ^ q ≤ C * ((n : ℝ) / critTime μ A B α k x) ^ q :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT_nonneg q)
  linarith

end SmallServicePowerBound

#print axioms iid_prod_max_le
#print axioms truncated_net_mean_le
#print axioms truncated_net_sq_le
#print axioms small_service_power_bound
#print axioms critical_power_bound

end

end FossHalfLoad