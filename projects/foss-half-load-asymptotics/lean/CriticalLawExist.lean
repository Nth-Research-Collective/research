import CriticalMomentsStable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

section JointCharFunBridge

/-- Common bridge for constructing `CriticalLaw α (P.map Φ)` from a measurable path map
    `Φ : Ω → Path` with `Φ ω 0 = 0`, boundedness on `[0, 1] ∩ ℚ` a.s., and the exact
    joint characteristic function of finite disjoint increments. -/
theorem criticalLaw_of_jointCharFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} {Φ : Ω → Path}
    (hΦ : ∀ q : ℚ, Measurable (fun ω => Φ ω q))
    (h0bdd : ∀ᵐ ω ∂P, Φ ω 0 = 0 ∧ BddAbove ((Φ ω) '' Set.Icc (0 : ℚ) 1))
    (hjoint : ∀ (n : ℕ) (a : Fin (n + 1) → ℚ), StrictMono a → 0 ≤ a 0 → ∀ t : Fin n → ℝ,
      ∫ ω, Complex.exp (((∑ i : Fin n, t i * (Φ ω (a i.succ) - Φ ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I) ∂P =
        ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) * characteristicExponent α (t i))) :
    CriticalLaw α (P.map Φ) := by
  have hΦ_meas : Measurable Φ := measurable_pi_lambda Φ hΦ
  haveI : IsProbabilityMeasure (P.map Φ) := Measure.isProbabilityMeasure_map hΦ_meas.aemeasurable
  -- 1. Support and boundedness on [0, 1] ∩ ℚ
  have hset_meas : MeasurableSet {f : Path | f 0 = 0 ∧ BddAbove (f '' Set.Icc (0 : ℚ) 1)} := by
    have heq : {f : Path | f 0 = 0 ∧ BddAbove (f '' Set.Icc (0 : ℚ) 1)} =
        {f : Path | f 0 = 0} ∩
          (⋃ M : ℕ, ⋂ q : ℚ, ⋂ (_ : 0 ≤ q ∧ q ≤ 1), {f : Path | f q ≤ (M : ℝ)}) := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, and_congr_right_iff]
      intro _
      constructor
      · rintro ⟨C, hC⟩
        obtain ⟨M, hM⟩ := exists_nat_ge C
        exact ⟨M, fun q hq => (hC ⟨q, hq, rfl⟩).trans hM⟩
      · rintro ⟨M, hM⟩
        refine ⟨(M : ℝ), ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact hM q hq
    rw [heq]
    refine (measurableSet_eq_fun (measurable_pi_apply (0 : ℚ)) measurable_const).inter ?_
    exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply q) measurable_const
  have hae_map : ∀ᵐ f ∂(P.map Φ), f 0 = 0 ∧ BddAbove (f '' Set.Icc (0 : ℚ) 1) := by
    rw [ae_map_iff hΦ_meas.aemeasurable hset_meas]
    exact h0bdd
  -- 2. Single-increment characteristic function
  have hsingle : ∀ a b : ℚ, 0 ≤ a → a ≤ b → ∀ u : ℝ,
      (∫ f : Path, Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I) ∂(P.map Φ)) =
        Complex.exp ((((b - a : ℚ) : ℝ) : ℂ) * characteristicExponent α u) := by
    intro a b ha hab u
    have hpull : (∫ f : Path, Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I) ∂(P.map Φ)) =
        ∫ ω, Complex.exp (((u * (Φ ω b - Φ ω a) : ℝ) : ℂ) * Complex.I) ∂P := by
      refine integral_map hΦ_meas.aemeasurable ?_
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul ((measurable_pi_apply b).sub (measurable_pi_apply a)))).mul measurable_const)).aestronglyMeasurable
    rw [hpull]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [probReal_univ]
    · let pts : Fin 2 → ℚ := ![a, b]
      have hpts_mono : StrictMono pts := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [pts]
      have h1 := hjoint 1 pts hpts_mono (by simpa [pts] using ha) ![u]
      simpa [pts, Fin.sum_univ_one, Fin.prod_univ_one] using h1
  -- 3. Independence of disjoint increments via iIndepFun_iff_charFun_pi
  have hindep : ∀ (n : ℕ) (a : Fin (n + 1) → ℚ), StrictMono a → 0 ≤ a 0 →
      iIndepFun (fun (i : Fin n) (f : Path) => f (a i.succ) - f (a i.castSucc)) (P.map Φ) := by
    intro n a ha_mono ha0
    let X : Fin n → Path → ℝ := fun i f => f (a i.succ) - f (a i.castSucc)
    have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    rw [iIndepFun_iff_charFun_pi (fun i => (hX_meas i).aemeasurable)]
    intro t
    have htoLp_meas : Measurable (fun f : Path => WithLp.toLp 2 (fun i : Fin n => X i f)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp (measurable_pi_lambda _ hX_meas)
    have hlhs : charFun ((P.map Φ).map (fun f : Path => WithLp.toLp 2 (fun i : Fin n => X i f))) t =
        ∫ ω, Complex.exp (((∑ i : Fin n, t i * (Φ ω (a i.succ) - Φ ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply, Measure.map_map htoLp_meas hΦ_meas]
      have h1 := integral_map (μ := P) (htoLp_meas.comp hΦ_meas).aemeasurable
        (f := fun y : PiLp 2 (fun _ : Fin n => ℝ) => Complex.exp ((inner ℝ y t : ℂ) * Complex.I))
        (by fun_prop)
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have hinner : inner ℝ (WithLp.toLp 2 (fun i : Fin n => X i (Φ ω))) t =
          ∑ i : Fin n, t i * (Φ ω (a i.succ) - Φ ω (a i.castSucc)) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [X, mul_comm]
      simp [hinner]
    have hrhs : ∏ i : Fin n, charFun ((P.map Φ).map (X i)) (t i) =
        ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) * characteristicExponent α (t i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [charFun_apply_real]
      have h1 := integral_map (μ := P.map Φ) (hX_meas i).aemeasurable
        (f := fun x : ℝ => Complex.exp ((t i : ℂ) * (x : ℂ) * Complex.I)) (by fun_prop)
      rw [h1]
      have h0_le : 0 ≤ a i.castSucc := ha0.trans (ha_mono.monotone (Fin.zero_le _))
      have hle : a i.castSucc ≤ a i.succ := (ha_mono i.castSucc_lt_succ).le
      simpa [X, Complex.ofReal_mul] using hsingle (a i.castSucc) (a i.succ) h0_le hle (t i)
    rw [hlhs, hrhs]
    exact hjoint n a ha_mono ha0 (fun i => t i)
  exact ⟨inferInstance, hae_map, hsingle, hindep⟩

end JointCharFunBridge

section GaussianExistence

/-- Base Schauder function on `[0, 1]`, extended constantly outside `[0, 1]`. -/
def schauder0 (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Level-`l`, index-`k` Schauder tent function (`0 ≤ k < 2^l`) on `[0, 1]`. -/
def schauderLevel (l k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ ((l : ℝ) / 2) *
    max 0 ((1 / ((2 ^ (l + 1) : ℕ) : ℝ)) - |t - (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)|)

/-- Length of `[a, b] ∩ [k / 2^N, (k + 1) / 2^N]` for `0 ≤ a ≤ b ≤ 1`. -/
def cellLen (N : ℕ) (a b : ℝ) (k : ℕ) : ℝ :=
  max 0 (min b (((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ)) - max a ((k : ℝ) / ((2 ^ N : ℕ) : ℝ)))

private lemma cellLen_nonneg (N : ℕ) (a b : ℝ) (k : ℕ) : 0 ≤ cellLen N a b k := le_max_left _ _

private lemma cellLen_le_step (N : ℕ) (a b : ℝ) (k : ℕ) :
    cellLen N a b k ≤ 1 / ((2 ^ N : ℕ) : ℝ) := by
  unfold cellLen
  refine max_le (by positivity) ?_
  have h1 : min b (((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ) :=
    min_le_right _ _
  have h2 : (k : ℝ) / ((2 ^ N : ℕ) : ℝ) ≤ max a ((k : ℝ) / ((2 ^ N : ℕ) : ℝ)) := le_max_right _ _
  have h3 : ((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ) - (k : ℝ) / ((2 ^ N : ℕ) : ℝ) =
      1 / ((2 ^ N : ℕ) : ℝ) := by
    push_cast; ring
  linarith

private lemma cellLen_add_pair (N : ℕ) {a b : ℝ} (_hab : a ≤ b) (k : ℕ) :
    cellLen (N + 1) a b (2 * k) + cellLen (N + 1) a b (2 * k + 1) = cellLen N a b k := by
  unfold cellLen
  set L : ℝ := (k : ℝ) / ((2 ^ N : ℕ) : ℝ)
  set M : ℝ := ((2 * k + 1 : ℕ) : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)
  set R : ℝ := ((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ)
  have h2N : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  have h2N1 : ((2 ^ (N + 1) : ℕ) : ℝ) = 2 * ((2 ^ N : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  have hL_eq : ((2 * k : ℕ) : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) = L := by
    dsimp only [L]; rw [h2N1]; push_cast; field_simp [h2N]
  have hR_eq : ((2 * k + 1 + 1 : ℕ) : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) = R := by
    dsimp only [R]; rw [h2N1]; push_cast; field_simp [h2N]; ring
  have hLM : L ≤ M := by
    dsimp only [L, M]; rw [h2N1]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
  have hMR : M ≤ R := by
    dsimp only [M, R]; rw [h2N1]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
  rw [hL_eq, hR_eq]
  change max 0 (min b M - max a L) + max 0 (min b R - max a M) = max 0 (min b R - max a L)
  rcases le_total b M with hbM | hMb
  · -- b ≤ M: second term is 0, min b R = b = min b M
    have h2 : min b R - max a M ≤ 0 := by linarith [min_le_left b R, le_max_right a M]
    rw [max_eq_left h2, add_zero, min_eq_left hbM, min_eq_left (hbM.trans hMR)]
  · rcases le_total a M with haM | hMa
    · -- a ≤ M ≤ b: both terms are ≥ 0
      have h1 : 0 ≤ min b M - max a L := by
        rw [min_eq_right hMb]; exact sub_nonneg.mpr (max_le haM hLM)
      have h2 : 0 ≤ min b R - max a M := by
        rw [max_eq_right haM]; exact sub_nonneg.mpr (le_min hMb hMR)
      have h3 : 0 ≤ min b R - max a L := by
        exact sub_nonneg.mpr (le_trans (max_le haM hLM) (le_min hMb hMR))
      rw [max_eq_right h1, max_eq_right h2, max_eq_right h3, min_eq_right hMb, max_eq_right haM]
      ring
    · -- M ≤ a ≤ b: first term is 0, max a L = a = max a M
      have h1 : min b M - max a L ≤ 0 := by linarith [min_le_right b M, le_max_left a L]
      rw [max_eq_left h1, zero_add, max_eq_left hMa, max_eq_left (hLM.trans hMa)]

private lemma schauderLevel_sub_eq_cellLen (l k : ℕ) {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1) :
    schauderLevel l k b - schauderLevel l k a =
      (2 : ℝ) ^ ((l : ℝ) / 2) * (cellLen (l + 1) a b (2 * k) - cellLen (l + 1) a b (2 * k + 1)) := by
  unfold schauderLevel cellLen
  rw [← mul_sub]
  congr 1
  set h : ℝ := 1 / ((2 ^ (l + 1) : ℕ) : ℝ)
  set x₀ : ℝ := ((2 * k : ℕ) : ℝ) / ((2 ^ (l + 1) : ℕ) : ℝ)
  set x₁ : ℝ := ((2 * k + 1 : ℕ) : ℝ) / ((2 ^ (l + 1) : ℕ) : ℝ)
  set x₂ : ℝ := ((2 * k + 1 + 1 : ℕ) : ℝ) / ((2 ^ (l + 1) : ℕ) : ℝ)
  have hh_pos : 0 < h := by positivity
  have hx1_eq : (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ) = x₁ := by dsimp [x₁]; push_cast; rfl
  have hx0_eq : x₁ - h = x₀ := by dsimp [x₀, x₁, h]; push_cast; ring
  have hx2_eq : x₁ + h = x₂ := by dsimp [x₁, x₂, h]; push_cast; ring
  rw [hx1_eq]
  -- Pointwise identity for any t ∈ ℝ:
  -- max 0 (h - |t - x₁|) = max 0 (min t x₁ - x₀) - max 0 (min t x₂ - x₁)
  have htent : ∀ t : ℝ,
      max 0 (h - |t - x₁|) = max 0 (min t x₁ - x₀) - max 0 (min t x₂ - x₁) := by
    intro t
    rcases le_total t x₁ with ht1 | h1t
    · rw [abs_of_nonpos (sub_nonpos.mpr ht1), min_eq_left ht1,
        min_eq_left (by linarith : t ≤ x₂), max_eq_left (by linarith : t - x₁ ≤ 0), sub_zero]
      congr 1; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h1t), min_eq_right h1t,
        show x₁ - x₀ = h by linarith, max_eq_right hh_pos.le]
      rcases le_total t x₂ with ht2 | h2t
      · rw [min_eq_left ht2, max_eq_right (by linarith : 0 ≤ t - x₁), max_eq_right (by linarith : 0 ≤ h - (t - x₁))]
      · rw [min_eq_right h2t, show x₂ - x₁ = h by linarith, max_eq_right hh_pos.le,
          max_eq_left (by linarith : h - (t - x₁) ≤ 0), sub_self]
  have hdiff_seg : ∀ L R : ℝ, L ≤ R →
      max 0 (min b R - L) - max 0 (min a R - L) = max 0 (min b R - max a L) := by
    intro L R hLR
    rcases le_total a L with haL | hLa
    · have hmin_a : min a R - L ≤ 0 := by linarith [min_le_left a R]
      rw [max_eq_right haL, max_eq_left hmin_a, sub_zero]
    · rcases le_total a R with haR | hRa
      · rw [max_eq_left hLa, min_eq_left haR, max_eq_right (by linarith : 0 ≤ a - L),
          max_eq_right (by linarith [le_min (hLa.trans hab) hLR] : 0 ≤ min b R - L),
          max_eq_right (by exact sub_nonneg.mpr (le_min hab haR))]
        ring
      · rw [max_eq_left hLa, min_eq_right hRa, min_eq_right (hRa.trans hab),
          max_eq_right (by linarith : 0 ≤ R - L), sub_self, max_eq_left (by linarith : R - a ≤ 0)]
  rw [htent b, htent a]
  have h1 := hdiff_seg x₀ x₁ (by linarith)
  have h2 := hdiff_seg x₁ x₂ (by linarith)
  linarith

/-- Telescoping discrete Parseval identity for Schauder functions on `[0, 1]`. -/
private lemma schauder_parseval_finite {p : ℕ} (c a b : Fin p → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ 1) (N : ℕ) :
    (∑ r : Fin p, c r * (schauder0 (b r) - schauder0 (a r))) ^ (2 : ℕ) +
      ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l),
        (∑ r : Fin p, c r * (schauderLevel l k (b r) - schauderLevel l k (a r))) ^ (2 : ℕ) =
    ((2 ^ N : ℕ) : ℝ) * ∑ k ∈ Finset.range (2 ^ N), (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) := by
  let v : ℕ → ℕ → ℝ := fun M k => ∑ r : Fin p, c r * cellLen M (a r) (b r) k
  have hv_pair : ∀ M k, v (M + 1) (2 * k) + v (M + 1) (2 * k + 1) = v M k := fun M k => by
    simp only [v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add, cellLen_add_pair M (hab r) k]
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, Nat.cast_one, one_mul,
      Finset.range_one, Finset.sum_singleton]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    unfold schauder0 cellLen
    simp only [Nat.cast_zero, pow_zero, Nat.cast_one, div_one, zero_add]
    rw [min_eq_right (hb r), max_eq_right ((ha r).trans (hab r)),
      min_eq_right ((hab r).trans (hb r)), max_eq_right (ha r),
      min_eq_left (hb r), max_eq_left (ha r),
      max_eq_right (sub_nonneg.mpr (hab r))]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    -- Rewrite level-N Schauder sum using schauderLevel_sub_eq_cellLen
    have hlevel : ∑ k ∈ Finset.range (2 ^ N),
        (∑ r : Fin p, c r * (schauderLevel N k (b r) - schauderLevel N k (a r))) ^ (2 : ℕ) =
        ((2 ^ N : ℕ) : ℝ) * ∑ k ∈ Finset.range (2 ^ N),
          (v (N + 1) (2 * k) - v (N + 1) (2 * k + 1)) ^ (2 : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsum_eq : ∑ r : Fin p, c r * (schauderLevel N k (b r) - schauderLevel N k (a r)) =
          (2 : ℝ) ^ ((N : ℝ) / 2) * (v (N + 1) (2 * k) - v (N + 1) (2 * k + 1)) := by
        dsimp only [v]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [schauderLevel_sub_eq_cellLen N k (ha r) (hab r) (hb r)]
        ring
      rw [hsum_eq, mul_pow]
      have hpow : ((2 : ℝ) ^ ((N : ℝ) / 2)) ^ (2 : ℕ) = ((2 ^ N : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          show ((N : ℝ) / 2) * ((2 : ℕ) : ℝ) = (N : ℝ) by push_cast; ring,
          Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow]
    rw [hlevel, ← mul_add, ← Finset.sum_add_distrib]
    have halg : ∑ k ∈ Finset.range (2 ^ N),
        (v N k ^ (2 : ℕ) + (v (N + 1) (2 * k) - v (N + 1) (2 * k + 1)) ^ (2 : ℕ)) =
        2 * ∑ j ∈ Finset.range (2 ^ (N + 1)), v (N + 1) j ^ (2 : ℕ) := by
      have hpair_sum : ∀ M : ℕ, ∑ k ∈ Finset.range M, (v (N + 1) (2 * k) ^ (2 : ℕ) + v (N + 1) (2 * k + 1) ^ (2 : ℕ)) =
          ∑ j ∈ Finset.range (2 * M), v (N + 1) j ^ (2 : ℕ) := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ, ihM, show 2 * (M + 1) = 2 * M + 1 + 1 by ring,
            Finset.sum_range_succ, Finset.sum_range_succ]
          ring
      have h1 : ∑ k ∈ Finset.range (2 ^ N),
          (v N k ^ (2 : ℕ) + (v (N + 1) (2 * k) - v (N + 1) (2 * k + 1)) ^ (2 : ℕ)) =
          2 * ∑ k ∈ Finset.range (2 ^ N), (v (N + 1) (2 * k) ^ (2 : ℕ) + v (N + 1) (2 * k + 1) ^ (2 : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hv_pair N k]; ring
      rw [h1, hpair_sum (2 ^ N), show 2 * 2 ^ N = 2 ^ (N + 1) by rw [pow_succ]; ring]
    rw [halg, ← mul_assoc]
    congr 1
    rw [pow_succ]; push_cast; ring

/-- As `N → ∞`, the discrete Parseval sum converges to `∑ r, c_r^2 * (b_r - a_r)` for pairwise
    interior-disjoint intervals `[a_r, b_r] ⊆ [0, 1]`. -/
private lemma schauder_parseval_tendsto {p : ℕ} (c a b : Fin p → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ 1)
    (hdisj : ∀ r₁ r₂ : Fin p, r₁ ≠ r₂ → b r₁ ≤ a r₂ ∨ b r₂ ≤ a r₁) :
    Tendsto (fun N : ℕ =>
      (∑ r : Fin p, c r * (schauder0 (b r) - schauder0 (a r))) ^ (2 : ℕ) +
      ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l),
        (∑ r : Fin p, c r * (schauderLevel l k (b r) - schauderLevel l k (a r))) ^ (2 : ℕ))
      atTop (𝓝 (∑ r : Fin p, c r ^ (2 : ℕ) * (b r - a r))) := by
  simp_rw [schauder_parseval_finite c a b ha hab hb]
  -- Bound |2^N * ∑_k v_k^2 - ∑_r c_r^2 (b_r - a_r)| ≤ C / 2^N
  let M_c : ℝ := ∑ r : Fin p, |c r|
  have hM_nn : 0 ≤ M_c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdom : Tendsto (fun N : ℕ => (4 * (p : ℝ) * (M_c ^ (2 : ℕ) + 1)) / ((2 ^ N : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((2 ^ N : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cast_pow] using tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have h2 := h1.const_mul (4 * (p : ℝ) * (M_c ^ (2 : ℕ) + 1))
    simp only [mul_one_div, mul_zero] at h2
    exact h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hdom
  -- Partition cell indices k < 2^N: interior cells vs boundary cells (at most 2*p boundary cells)
  have hsum_cell : ∀ r : Fin p, ∑ k ∈ Finset.range (2 ^ N), cellLen N (a r) (b r) k = b r - a r := by
    intro r
    have hrec : ∀ M : ℕ, ∑ k ∈ Finset.range (2 ^ M), cellLen M (a r) (b r) k =
        cellLen 0 (a r) (b r) 0 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have hpair : ∑ k ∈ Finset.range (2 ^ M),
            (cellLen (M + 1) (a r) (b r) (2 * k) + cellLen (M + 1) (a r) (b r) (2 * k + 1)) =
            ∑ j ∈ Finset.range (2 ^ (M + 1)), cellLen (M + 1) (a r) (b r) j := by
          have hgen : ∀ K : ℕ, ∑ k ∈ Finset.range K,
              (cellLen (M + 1) (a r) (b r) (2 * k) + cellLen (M + 1) (a r) (b r) (2 * k + 1)) =
              ∑ j ∈ Finset.range (2 * K), cellLen (M + 1) (a r) (b r) j := by
            intro K
            induction K with
            | zero => simp
            | succ K ihK =>
              rw [Finset.sum_range_succ, ihK, show 2 * (K + 1) = 2 * K + 1 + 1 by ring,
                Finset.sum_range_succ, Finset.sum_range_succ]; ring
          rw [hgen (2 ^ M), show 2 * 2 ^ M = 2 ^ (M + 1) by rw [pow_succ]; ring]
        rw [← hpair]
        simp_rw [cellLen_add_pair M (hab r)]
        exact ih
    rw [hrec N]
    unfold cellLen
    simp only [Nat.cast_zero, pow_zero, Nat.cast_one, div_one, zero_add]
    rw [min_eq_left (hb r), max_eq_left (ha r), max_eq_right (sub_nonneg.mpr (hab r))]
  -- Write ∑ r, c r ^ 2 * (b r - a r) = ∑ k < 2^N, ∑ r, c r ^ 2 * cellLen N (a r) (b r) k
  have hrhs_eq : ∑ r : Fin p, c r ^ (2 : ℕ) * (b r - a r) =
      ∑ k ∈ Finset.range (2 ^ N), ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, hsum_cell r]
  rw [hrhs_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  -- Define boundary cells: k such that ∃ r, a r ∈ (k/2^N, (k+1)/2^N) ∨ b r ∈ (k/2^N, (k+1)/2^N)
  classical
  let isBdry : ℕ → Prop := fun k =>
    ∃ r : Fin p,
      ((k : ℝ) / ((2 ^ N : ℕ) : ℝ) < a r ∧ a r < ((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ)) ∨
      ((k : ℝ) / ((2 ^ N : ℕ) : ℝ) < b r ∧ b r < ((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ))
  -- For non-boundary k, the difference is EXACTLY 0!
  have hzero_nonbdry : ∀ k ∈ Finset.range (2 ^ N), ¬ isBdry k →
      ((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) -
        ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k = 0 := by
    intro k _ hnb
    set L : ℝ := (k : ℝ) / ((2 ^ N : ℕ) : ℝ)
    set R : ℝ := ((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ)
    have hRL : R - L = 1 / ((2 ^ N : ℕ) : ℝ) := by dsimp [L, R]; push_cast; ring
    have hLR : L < R := by rw [← sub_pos, hRL]; positivity
    -- For every r, either cellLen N (a r) (b r) k = 0 or (a r ≤ L ∧ R ≤ b r, so cellLen = 1/2^N)
    have hdich : ∀ r : Fin p,
        cellLen N (a r) (b r) k = 0 ∨ (a r ≤ L ∧ R ≤ b r ∧ cellLen N (a r) (b r) k = 1 / ((2 ^ N : ℕ) : ℝ)) := by
      intro r
      have hna : ¬ (L < a r ∧ a r < R) := fun h => hnb ⟨r, Or.inl h⟩
      have hnb' : ¬ (L < b r ∧ b r < R) := fun h => hnb ⟨r, Or.inr h⟩
      by_cases haL : a r ≤ L
      · by_cases hbR : R ≤ b r
        · right
          refine ⟨haL, hbR, ?_⟩
          unfold cellLen
          rw [min_eq_right hbR, max_eq_right haL, show R - L = 1 / ((2 ^ N : ℕ) : ℝ) from hRL,
            max_eq_right (by positivity)]
        · left
          have hbL : b r ≤ L := by by_contra h; exact hnb' ⟨lt_of_not_ge h, lt_of_not_ge hbR⟩
          unfold cellLen
          exact max_eq_left (by linarith [min_le_left (b r) R, le_max_right (a r) L])
      · left
        have hRa : R ≤ a r := by by_contra h; exact hna ⟨lt_of_not_ge haL, lt_of_not_ge h⟩
        unfold cellLen
        exact max_eq_left (by linarith [min_le_right (b r) R, le_max_left (a r) L])
    -- At most ONE r can satisfy the second case (by hdisj!)
    by_cases hex : ∃ r : Fin p, a r ≤ L ∧ R ≤ b r ∧ cellLen N (a r) (b r) k = 1 / ((2 ^ N : ℕ) : ℝ)
    · obtain ⟨r₀, hr₀⟩ := hex
      have hother : ∀ r : Fin p, r ≠ r₀ → cellLen N (a r) (b r) k = 0 := by
        intro r hne
        rcases hdich r with h0 | ⟨ha', hb', _⟩
        · exact h0
        · rcases hdisj r r₀ hne with h1 | h2 <;> linarith
      rw [Finset.sum_eq_single r₀ (fun r _ hne => by rw [hother r hne, mul_zero]) (by simp),
        Finset.sum_eq_single r₀ (fun r _ hne => by rw [hother r hne, mul_zero]) (by simp),
        hr₀.2.2]
      have h2N : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h2N]; ring
    · push Not at hex
      have hall0 : ∀ r : Fin p, cellLen N (a r) (b r) k = 0 := fun r =>
        (hdich r).resolve_right (fun h => hex r h.1 h.2.1 h.2.2)
      simp [hall0]
  -- Bound each boundary term by 2 * M_c^2 / 2^N
  have hterm_bdry : ∀ k,
      |((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) -
        ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k| ≤
      2 * M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ) := by
    intro k
    have hv_abs : |∑ r : Fin p, c r * cellLen N (a r) (b r) k| ≤ M_c / ((2 ^ N : ℕ) : ℝ) := by
      calc
        |∑ r : Fin p, c r * cellLen N (a r) (b r) k|
            ≤ ∑ r : Fin p, |c r * cellLen N (a r) (b r) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin p, |c r| * (1 / ((2 ^ N : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_of_nonneg (cellLen_nonneg N _ _ _)]
              exact mul_le_mul_of_nonneg_left (cellLen_le_step N _ _ _) (abs_nonneg _)
        _ = M_c / ((2 ^ N : ℕ) : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
    have h1 : ((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) ≤
        M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ) := by
      have hsq : (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) ≤ (M_c / ((2 ^ N : ℕ) : ℝ)) ^ (2 : ℕ) := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv_abs 2
      have h2N : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
      calc
        ((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ)
            ≤ ((2 ^ N : ℕ) : ℝ) * (M_c / ((2 ^ N : ℕ) : ℝ)) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ) := by field_simp [h2N]
    have h2 : ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k ≤ M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ) := by
      have hsum_sq : ∑ r : Fin p, c r ^ (2 : ℕ) ≤ M_c ^ (2 : ℕ) := by
        have hle : ∀ r : Fin p, c r ^ (2 : ℕ) ≤ |c r| * M_c := fun r => by
          rw [← sq_abs (c r), sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r))
            (abs_nonneg _)
        calc
          ∑ r : Fin p, c r ^ (2 : ℕ) ≤ ∑ r : Fin p, |c r| * M_c := Finset.sum_le_sum fun r _ => hle r
          _ = M_c ^ (2 : ℕ) := by rw [← Finset.sum_mul, sq]
      calc
        ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k
            ≤ ∑ r : Fin p, c r ^ (2 : ℕ) * (1 / ((2 ^ N : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (cellLen_le_step N _ _ _) (sq_nonneg _)
        _ = (∑ r : Fin p, c r ^ (2 : ℕ)) / ((2 ^ N : ℕ) : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
        _ ≤ M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ) := div_le_div_of_nonneg_right hsum_sq (by positivity)
    have h1_nn : 0 ≤ ((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) := by positivity
    have h2_nn : 0 ≤ ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k :=
      Finset.sum_nonneg fun r _ => mul_nonneg (sq_nonneg _) (cellLen_nonneg N _ _ _)
    have h2eq : 2 * M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ) = 2 * (M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ)) := by ring
    rw [abs_le]; constructor <;> linarith
  -- Count boundary cells: at most 2 * p (each a_r or b_r lies in at most 1 open cell (k/2^N, (k+1)/2^N))
  let Bset := (Finset.range (2 ^ N)).filter (fun k => isBdry k)
  have hBset_card : Bset.card ≤ 2 * p := by
    let hit : ℝ → Finset ℕ := fun x =>
      (Finset.range (2 ^ N)).filter (fun k =>
        (k : ℝ) / ((2 ^ N : ℕ) : ℝ) < x ∧ x < ((k + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ))
    have hhit_card : ∀ x : ℝ, (hit x).card ≤ 1 := fun x =>
      Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => by
        simp only [hit, Finset.mem_filter] at hk₁ hk₂
        have h2N : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
        have h1 : (k₁ : ℝ) < ((k₂ + 1 : ℕ) : ℝ) := by
          have := lt_trans hk₁.2.1 hk₂.2.2
          exact (div_lt_div_iff_of_pos_right h2N).mp this
        have h2 : (k₂ : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by
          have := lt_trans hk₂.2.1 hk₁.2.2
          exact (div_lt_div_iff_of_pos_right h2N).mp this
        have h1' : k₁ < k₂ + 1 := by exact_mod_cast h1
        have h2' : k₂ < k₁ + 1 := by exact_mod_cast h2
        omega
    have hsub : Bset ⊆ Finset.univ.biUnion (fun r : Fin p => hit (a r) ∪ hit (b r)) := by
      intro k hk
      simp only [Bset, Finset.mem_filter, isBdry] at hk
      obtain ⟨hk_r, r, ha_hit | hb_hit⟩ := hk
      · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk_r, ha_hit⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk_r, hb_hit⟩)⟩
    calc
      Bset.card ≤ (Finset.univ.biUnion (fun r : Fin p => hit (a r) ∪ hit (b r))).card := Finset.card_le_card hsub
      _ ≤ ∑ r : Fin p, (hit (a r) ∪ hit (b r)).card := Finset.card_biUnion_le
      _ ≤ ∑ r : Fin p, ((hit (a r)).card + (hit (b r)).card) :=
            Finset.sum_le_sum fun r _ => Finset.card_union_le _ _
      _ ≤ ∑ _r : Fin p, 2 := Finset.sum_le_sum fun r _ => by have := hhit_card (a r); have := hhit_card (b r); omega
      _ = 2 * p := by simp [Finset.sum_const, mul_comm]
  calc
    |∑ k ∈ Finset.range (2 ^ N), (((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) -
        ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k)|
        ≤ ∑ k ∈ Finset.range (2 ^ N), |((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) -
            ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Bset, |((2 ^ N : ℕ) : ℝ) * (∑ r : Fin p, c r * cellLen N (a r) (b r) k) ^ (2 : ℕ) -
            ∑ r : Fin p, c r ^ (2 : ℕ) * cellLen N (a r) (b r) k| := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
          have hnb : ¬ isBdry k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
          rw [hzero_nonbdry k hk hnb, abs_zero]
    _ ≤ ∑ _k ∈ Bset, (2 * M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ)) := Finset.sum_le_sum fun k _ => hterm_bdry k
    _ = (Bset.card : ℝ) * (2 * M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ)) := by simp [Finset.sum_const]
    _ ≤ (2 * (p : ℝ)) * (2 * M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ)) := by
          have hcard' : (Bset.card : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hBset_card
          exact mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ ≤ (4 * (p : ℝ) * (M_c ^ (2 : ℕ) + 1)) / ((2 ^ N : ℕ) : ℝ) := by
          rw [show (2 * (p : ℝ)) * (2 * M_c ^ (2 : ℕ) / ((2 ^ N : ℕ) : ℝ)) =
            (4 * (p : ℝ) * M_c ^ (2 : ℕ)) / ((2 ^ N : ℕ) : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) (by positivity)

/-- Sample space for stitched Lévy-Ciesielski Brownian motion on `[0, ∞)`:
    block `m : ℕ` drives `[m, m + 1]`, index `0` is `G_{m,0}`, index `2^l + k` is `G_{m,l,k}`. -/
abbrev GaussSpace := (ℕ × ℕ) → ℝ

def gaussMeasure : Measure GaussSpace := Measure.infinitePi (fun _ => gaussianReal 0 1)

private lemma isProbabilityMeasure_gaussMeasure : IsProbabilityMeasure gaussMeasure := by
  unfold gaussMeasure; infer_instance

/-- Level-`l` contribution to unit-interval Brownian motion on block `m`. -/
def unitBMLevel (m l : ℕ) (ω : GaussSpace) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ l), ω (m, 2 ^ l + k) * schauderLevel l k t

/-- Stitched Lévy-Ciesielski Brownian motion path at rational time `q : ℚ`. -/
def stitchedBM (ω : GaussSpace) (q : ℚ) : ℝ :=
  if q ≤ 0 then 0
  else
    let M : ℕ := Nat.floor (q : ℝ)
    let frac : ℝ := (q : ℝ) - (M : ℝ)
    (∑ m ∈ Finset.range M, ω (m, 0)) +
      ω (M, 0) * schauder0 frac +
      ∑' l : ℕ, unitBMLevel M l ω frac

/-- Finite level-`N` approximation to `stitchedBM`. -/
def stitchedBM_N (N : ℕ) (ω : GaussSpace) (q : ℚ) : ℝ :=
  if q ≤ 0 then 0
  else
    let M : ℕ := Nat.floor (q : ℝ)
    let frac : ℝ := (q : ℝ) - (M : ℝ)
    (∑ m ∈ Finset.range M, ω (m, 0)) +
      ω (M, 0) * schauder0 frac +
      ∑ l ∈ Finset.range N, unitBMLevel M l ω frac

private lemma schauderLevel_sum_le (l : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (2 ^ l), |schauderLevel l k t| ≤ (2 : ℝ) ^ (-((l : ℝ) / 2)) / 2 := by
  -- At most one k < 2^l has schauderLevel l k t ≠ 0, and each value is ≤ 2^(-l/2) / 2
  have hnn : ∀ k, 0 ≤ schauderLevel l k t := fun k => by
    unfold schauderLevel; exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
  have hle_each : ∀ k, schauderLevel l k t ≤ (2 : ℝ) ^ (-((l : ℝ) / 2)) / 2 := fun k => by
    unfold schauderLevel
    have h1 : max 0 ((1 / ((2 ^ (l + 1) : ℕ) : ℝ)) - |t - (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)|) ≤
        1 / ((2 ^ (l + 1) : ℕ) : ℝ) := max_le (by positivity) (by linarith [abs_nonneg (t - (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ))])
    calc
      (2 : ℝ) ^ ((l : ℝ) / 2) * max 0 _ ≤ (2 : ℝ) ^ ((l : ℝ) / 2) * (1 / ((2 ^ (l + 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-((l : ℝ) / 2)) / 2 := by
        have hpow : ((2 ^ (l + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((l : ℝ) + 1) := by
          rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_add (by norm_num),
            Real.rpow_natCast, Real.rpow_one]
        rw [hpow, one_div, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
        have h2 : (2 : ℝ) ^ ((l : ℝ) / 2 + -((l : ℝ) + 1)) = (2 : ℝ) ^ (-((l : ℝ) / 2)) * (2 : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [h2, Real.rpow_neg_one, ← div_eq_mul_inv]
  -- At most one k has schauderLevel l k t > 0
  have huniq : ∀ k₁ k₂ : ℕ, 0 < schauderLevel l k₁ t → 0 < schauderLevel l k₂ t → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    unfold schauderLevel at h1 h2
    have hm1 : 0 < (1 / ((2 ^ (l + 1) : ℕ) : ℝ)) - |t - (2 * (k₁ : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)| := by
      have := pos_of_mul_pos_right h1 (Real.rpow_nonneg (by norm_num) _)
      simpa [lt_max_iff] using this
    have hm2 : 0 < (1 / ((2 ^ (l + 1) : ℕ) : ℝ)) - |t - (2 * (k₂ : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)| := by
      have := pos_of_mul_pos_right h2 (Real.rpow_nonneg (by norm_num) _)
      simpa [lt_max_iff] using this
    have hdiff : |(2 * (k₁ : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ) - (2 * (k₂ : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)| <
        2 / ((2 ^ (l + 1) : ℕ) : ℝ) := by
      have htri := abs_sub_le ((2 * (k₁ : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)) t
        ((2 * (k₂ : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ))
      rw [abs_sub_comm ((2 * (k₁ : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)) t] at htri
      have htwo : 2 / ((2 ^ (l + 1) : ℕ) : ℝ) = 1 / ((2 ^ (l + 1) : ℕ) : ℝ) + 1 / ((2 ^ (l + 1) : ℕ) : ℝ) := by ring
      linarith
    have h2l : (0 : ℝ) < ((2 ^ (l + 1) : ℕ) : ℝ) := by positivity
    rw [← sub_div, abs_div, abs_of_pos h2l, div_lt_div_iff_of_pos_right h2l] at hdiff
    have hlt : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 := by
      have heq : (2 * (k₁ : ℝ) + 1) - (2 * (k₂ : ℝ) + 1) = 2 * ((k₁ : ℝ) - (k₂ : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdiff
      linarith
    have h1' : (k₁ : ℝ) - (k₂ : ℝ) < 1 := (abs_lt.mp hlt).2
    have h2' : (k₂ : ℝ) - (k₁ : ℝ) < 1 := by linarith [(abs_lt.mp hlt).1]
    have hk1 : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
    have hk2 : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
    omega
  by_cases hex : ∃ k ∈ Finset.range (2 ^ l), 0 < schauderLevel l k t
  · obtain ⟨k₀, hk₀, hpos₀⟩ := hex
    rw [Finset.sum_eq_single k₀]
    · rw [abs_of_nonneg (hnn k₀)]; exact hle_each k₀
    · intro k _ hne
      have hle0 : schauderLevel l k t ≤ 0 := by
        by_contra h; exact hne (huniq k k₀ (lt_of_not_ge h) hpos₀)
      rw [le_antisymm hle0 (hnn k), abs_zero]
    · intro hnot; exact absurd hk₀ hnot
  · push Not at hex
    have hall0 : ∀ k ∈ Finset.range (2 ^ l), |schauderLevel l k t| = 0 := fun k hk => by
      rw [le_antisymm (hex k hk) (hnn k), abs_zero]
    rw [Finset.sum_eq_zero hall0]
    positivity

/-- Almost surely, on every unit block `m : ℕ`, the Lévy-Ciesielski series converges absolutely
    and uniformly on `[0, 1]`. -/
private lemma gauss_level_summable_ae :
    ∀ᵐ ω ∂gaussMeasure, ∀ m : ℕ,
      ∃ B : ℕ → ℝ, Summable B ∧ ∀ l : ℕ, ∀ t : ℝ, |unitBMLevel m l ω t| ≤ B l := by
  haveI : IsProbabilityMeasure gaussMeasure := isProbabilityMeasure_gaussMeasure
  rw [ae_all_iff]
  intro m
  -- Borel-Cantelli: E_l = {ω | ∃ k < 2^l, 2 * (l + 1 : ℝ) < |ω (m, 2^l + k)|}
  -- Wait: P(|N(0, 1)| > 2*(l+1)) ≤ 2 * exp(-2*(l+1)^2) ≤ 2 * exp(-2*(l+1)), so 2^l * 2 * exp(-2*(l+1)) is summable!
  let E : ℕ → Set GaussSpace := fun l =>
    ⋃ k ∈ Finset.range (2 ^ l), {ω | 2 * ((l : ℝ) + 1) < |ω (m, 2 ^ l + k)|}
  have hsum_fin : ∑' l : ℕ, gaussMeasure (E l) ≠ ∞ := by
    have hper_l : ∀ l : ℕ, gaussMeasure (E l) ≤ ENNReal.ofReal (2 * ((2 / Real.exp 2) ^ l)) := by
      intro l
      have hcoord : ∀ k ∈ Finset.range (2 ^ l),
          gaussMeasure {ω | 2 * ((l : ℝ) + 1) < |ω (m, 2 ^ l + k)|} ≤
            ENNReal.ofReal (2 * Real.exp (-2 * ((l : ℝ) + 1))) := by
        intro k _
        have hmap : gaussMeasure.map (fun ω : GaussSpace => ω (m, 2 ^ l + k)) = gaussianReal 0 1 := by
          unfold gaussMeasure; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ => gaussianReal 0 1) (m, 2 ^ l + k)
        have hmeas_eq : gaussMeasure {ω | 2 * ((l : ℝ) + 1) < |ω (m, 2 ^ l + k)|} =
            gaussianReal 0 1 {x : ℝ | 2 * ((l : ℝ) + 1) < |x|} := by
          have h1 := Measure.map_apply (μ := gaussMeasure) (s := {x : ℝ | 2 * ((l : ℝ) + 1) < |x|})
            (measurable_pi_apply (m, 2 ^ l + k))
            (measurableSet_lt measurable_const continuous_abs.measurable)
          rw [hmap] at h1
          exact h1.symm
        rw [hmeas_eq]
        -- Chernoff bound on gaussianReal 0 1: P(|X| > r) ≤ 2 * P(X > r) ≤ 2 * exp(-r^2 / 2)
        set r : ℝ := 2 * ((l : ℝ) + 1)
        have hr_pos : 0 < r := by positivity
        have hsplit : {x : ℝ | r < |x|} = {x : ℝ | r < x} ∪ {x : ℝ | r < -x} := by
          ext x; simp [lt_abs]
        have hneg_eq : gaussianReal 0 1 {x : ℝ | r < -x} = gaussianReal 0 1 {x : ℝ | r < x} := by
          have hneg := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
          rw [neg_zero] at hneg
          have h1 := Measure.map_apply (μ := gaussianReal 0 1) (s := {x : ℝ | r < x})
            measurable_neg (measurableSet_lt measurable_const measurable_id)
          rw [hneg] at h1
          exact h1.symm
        have htail_pos : gaussianReal 0 1 {x : ℝ | r < x} ≤ ENNReal.ofReal (Real.exp (-r)) := by
          -- Use Chernoff with θ = 2: exp(-2 r + 2) ≤ exp(-r) since r ≥ 2!
          have hmarkov : ENNReal.ofReal (Real.exp (2 * r)) * gaussianReal 0 1 {x : ℝ | r < x} ≤
              ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * x)) ∂(gaussianReal 0 1) := by
            have hsub : {x : ℝ | r < x} ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (2 * r)) ≤ ENNReal.ofReal (Real.exp (2 * x))} :=
              fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [show r < x from hx]))
            exact (mul_le_mul_right (measure_mono hsub) _).trans
              (mul_meas_ge_le_lintegral ((measurable_const.mul measurable_id).exp.ennreal_ofReal) _)
          have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * x)) ∂(gaussianReal 0 1) =
              ENNReal.ofReal (Real.exp 2) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal 2)
              (ae_of_all _ fun _ => (Real.exp_pos _).le)]
            have h1 := mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
            have hval : mgf id (gaussianReal 0 1) 2 = Real.exp (0 * 2 + (1 : ℝ≥0) * 2 ^ (2 : ℕ) / 2) := by rw [h1]
            simp only [mgf, id_eq, NNReal.coe_one] at hval
            rw [hval]; norm_num
          rw [hmgf] at hmarkov
          have hpos : ENNReal.ofReal (Real.exp (2 * r)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          calc
            gaussianReal 0 1 {x : ℝ | r < x}
                = (ENNReal.ofReal (Real.exp (2 * r)))⁻¹ *
                    (ENNReal.ofReal (Real.exp (2 * r)) * gaussianReal 0 1 {x : ℝ | r < x}) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
            _ ≤ (ENNReal.ofReal (Real.exp (2 * r)))⁻¹ * ENNReal.ofReal (Real.exp 2) :=
                  mul_le_mul_right hmarkov _
            _ = ENNReal.ofReal (Real.exp (2 - 2 * r)) := by
                  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
                    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
                    ← Real.exp_neg, ← Real.exp_add]
                  congr 2; ring
            _ ≤ ENNReal.ofReal (Real.exp (-r)) := by
                  apply ENNReal.ofReal_le_ofReal
                  apply Real.exp_le_exp.mpr
                  have hr2 : 2 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) l]
                  linarith
        calc
          gaussianReal 0 1 {x : ℝ | r < |x|}
              ≤ gaussianReal 0 1 {x : ℝ | r < x} + gaussianReal 0 1 {x : ℝ | r < -x} := by
                rw [hsplit]; exact measure_union_le _ _
          _ = 2 * gaussianReal 0 1 {x : ℝ | r < x} := by rw [hneg_eq, two_mul]
          _ ≤ 2 * ENNReal.ofReal (Real.exp (-r)) := mul_le_mul_right htail_pos 2
          _ = ENNReal.ofReal (2 * Real.exp (-2 * ((l : ℝ) + 1))) := by
                rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; dsimp [r]; ring
      calc
        gaussMeasure (E l)
            ≤ ∑ k ∈ Finset.range (2 ^ l), gaussMeasure {ω | 2 * ((l : ℝ) + 1) < |ω (m, 2 ^ l + k)|} :=
              measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ Finset.range (2 ^ l), ENNReal.ofReal (2 * Real.exp (-2 * ((l : ℝ) + 1))) :=
              Finset.sum_le_sum hcoord
        _ = ENNReal.ofReal (((2 ^ l : ℕ) : ℝ) * (2 * Real.exp (-2 * ((l : ℝ) + 1)))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (2 * (2 / Real.exp 2) ^ l) := by
              apply ENNReal.ofReal_le_ofReal
              have hexp_split : Real.exp (-2 * ((l : ℝ) + 1)) = (Real.exp 2)⁻¹ ^ l * Real.exp (-2) := by
                rw [show -2 * ((l : ℝ) + 1) = (l : ℝ) * (-2) + (-2) by ring, Real.exp_add,
                  Real.exp_nat_mul, Real.exp_neg]
              have hexp_le1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
              rw [hexp_split, div_pow, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
              have h1 : (2 : ℝ) ^ l * (2 * ((Real.exp 2 ^ l)⁻¹ * Real.exp (-2))) =
                  2 * ((2 : ℝ) ^ l / Real.exp 2 ^ l) * Real.exp (-2) := by rw [div_eq_mul_inv]; ring
              rw [h1]
              exact mul_le_of_le_one_right (by positivity) hexp_le1
    have hratio : 2 / Real.exp 2 < 1 := by
      rw [div_lt_one (Real.exp_pos 2)]
      have h1 : (1 : ℝ) + 2 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      linarith
    have hsumm : Summable (fun l : ℕ => 2 * (2 / Real.exp 2) ^ l) :=
      (summable_geometric_of_lt_one (by positivity) hratio).mul_left 2
    have hlt : ∑' l : ℕ, gaussMeasure (E l) < ∞ := by
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hper_l) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    exact hlt.ne
  filter_upwards [ae_eventually_notMem hsum_fin] with ω hω
  obtain ⟨L, hL⟩ := eventually_atTop.mp hω
  let B : ℕ → ℝ := fun l =>
    if l < L then (∑ k ∈ Finset.range (2 ^ l), |ω (m, 2 ^ l + k)|) * ((2 : ℝ) ^ (-((l : ℝ) / 2)) / 2)
    else ((l : ℝ) + 1) * (2 : ℝ) ^ (-((l : ℝ) / 2))
  have hB_summ : Summable B := by
    -- Tail for l ≥ L is dominated by (l + 1) * (2^(-1/2))^l, which is summable (ratio test / compare with (3/4)^l)
    have htail_summ : Summable (fun l : ℕ => ((l : ℝ) + 1) * (2 : ℝ) ^ (-((l : ℝ) / 2))) := by
      have hbase_lt : (2 : ℝ) ^ (-(1 : ℝ) / 2) < (4 : ℝ) / 5 := by
        have hsq : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (2 : ℕ) < ((4 : ℝ) / 5) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
            show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 : ℝ) / 2)]
      -- Compare ((l+1) * (4/5)^l) with C * (9/10)^l: (l+1) * (8/9)^l → 0!
      have hratio_lt : (8 : ℝ) / 9 < 1 := by norm_num
      have hpol : ∀ l : ℕ, ((l : ℝ) + 1) * ((8 : ℝ) / 9) ^ l ≤ 10 := by
        intro l
        -- (9/8)^l = (1 + 1/8)^l ≥ 1 + l/8 ≥ (l + 1) / 8, so (l + 1) * (8/9)^l ≤ 8 ≤ 10!
        have hbern : 1 + (l : ℝ) * (1 / 8) ≤ (9 / 8 : ℝ) ^ l := by
          have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 8) l
          have h98 : (1 : ℝ) + 1 / 8 = 9 / 8 := by norm_num
          rw [h98] at h1
          exact h1
        have hinv : ((8 : ℝ) / 9) ^ l = ((9 / 8 : ℝ) ^ l)⁻¹ := by
          rw [← inv_pow]; congr 1; norm_num
        rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (9 : ℝ) / 10 < 1)).mul_left 10)
      have hpow : (2 : ℝ) ^ (-((l : ℝ) / 2)) = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ l := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [hpow]
      have h1 : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ l ≤ ((4 : ℝ) / 5) ^ l :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase_lt.le l
      have hsplit : ((4 : ℝ) / 5) ^ l = ((8 : ℝ) / 9) ^ l * ((9 : ℝ) / 10) ^ l := by
        rw [← mul_pow]; congr 1; norm_num
      calc
        ((l : ℝ) + 1) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ l
            ≤ ((l : ℝ) + 1) * ((4 : ℝ) / 5) ^ l := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (((l : ℝ) + 1) * ((8 : ℝ) / 9) ^ l) * ((9 : ℝ) / 10) ^ l := by rw [hsplit]; ring
        _ ≤ 10 * ((9 : ℝ) / 10) ^ l := mul_le_mul_of_nonneg_right (hpol l) (by positivity)
    rw [← summable_nat_add_iff L] at htail_summ ⊢
    refine htail_summ.congr fun l => ?_
    simp [B, show ¬ (l + L < L) by omega]
  refine ⟨B, hB_summ, fun l t => ?_⟩
  unfold unitBMLevel
  by_cases hl : l < L
  · simp only [B, hl, ↓reduceIte]
    have h1 : |∑ k ∈ Finset.range (2 ^ l), ω (m, 2 ^ l + k) * schauderLevel l k t| ≤
        ∑ k ∈ Finset.range (2 ^ l), |ω (m, 2 ^ l + k)| * |schauderLevel l k t| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => abs_mul _ _
    have h2 : ∑ k ∈ Finset.range (2 ^ l), |ω (m, 2 ^ l + k)| * |schauderLevel l k t| ≤
        (∑ k ∈ Finset.range (2 ^ l), |ω (m, 2 ^ l + k)|) * ((2 : ℝ) ^ (-((l : ℝ) / 2)) / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hs := schauderLevel_sum_le l t
      have hsingle : |schauderLevel l k t| ≤ ∑ j ∈ Finset.range (2 ^ l), |schauderLevel l j t| :=
        Finset.single_le_sum (f := fun j => |schauderLevel l j t|) (fun _ _ => abs_nonneg _) hk
      exact mul_le_mul_of_nonneg_left (hsingle.trans hs) (abs_nonneg _)
    exact h1.trans h2
  · simp only [B, hl, ↓reduceIte]
    have hnot : ω ∉ E l := hL l (Nat.le_of_not_lt hl)
    simp only [E, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    calc
      |∑ k ∈ Finset.range (2 ^ l), ω (m, 2 ^ l + k) * schauderLevel l k t|
          ≤ ∑ k ∈ Finset.range (2 ^ l), |ω (m, 2 ^ l + k)| * |schauderLevel l k t| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ l), (2 * ((l : ℝ) + 1)) * |schauderLevel l k t| :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hnot k hk) (abs_nonneg _)
      _ = (2 * ((l : ℝ) + 1)) * ∑ k ∈ Finset.range (2 ^ l), |schauderLevel l k t| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * ((l : ℝ) + 1)) * ((2 : ℝ) ^ (-((l : ℝ) / 2)) / 2) :=
            mul_le_mul_of_nonneg_left (schauderLevel_sum_le l t) (by positivity)
      _ = ((l : ℝ) + 1) * (2 : ℝ) ^ (-((l : ℝ) / 2)) := by ring

/-- Exact characteristic function of any finite linear combination of coordinates on `GaussSpace`. -/
private lemma gaussMeasure_charFun_finset (S : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℝ) :
    ∫ ω : GaussSpace, Complex.exp (((∑ p ∈ S, w p * ω p : ℝ) : ℂ) * Complex.I) ∂gaussMeasure =
      Complex.exp (((-(∑ p ∈ S, w p ^ (2 : ℕ)) / 2 : ℝ) : ℂ)) := by
  haveI : IsProbabilityMeasure gaussMeasure := isProbabilityMeasure_gaussMeasure
  have hind : iIndepFun (fun (p : ℕ × ℕ) (ω : GaussSpace) => ω p) gaussMeasure := by
    unfold gaussMeasure
    exact iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => gaussianReal 0 1) (X := fun _ x => x) (fun _ => measurable_id)
  -- Rewrite exp(i ∑ w_p ω_p) = ∏ exp(i w_p ω_p) and apply independence
  have hprod_eq : ∀ ω : GaussSpace,
      Complex.exp (((∑ p ∈ S, w p * ω p : ℝ) : ℂ) * Complex.I) =
        ∏ p ∈ S, Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I) := fun ω => by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hprod_eq]
  have hind_exp : iIndepFun (fun (p : ℕ × ℕ) (ω : GaussSpace) =>
      Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I)) gaussMeasure :=
    hind.comp (fun p x => Complex.exp (((w p * x : ℝ) : ℂ) * Complex.I))
      (fun p => Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul measurable_const))
  have hint_each : ∀ p : ℕ × ℕ, Integrable (fun ω : GaussSpace =>
      Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I)) gaussMeasure := fun p =>
    Integrable.of_bound
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (measurable_pi_apply p))).mul measurable_const)).aestronglyMeasurable
      1 (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  -- Prove ∫ ∏_{p ∈ S} Z p = ∏_{p ∈ S} ∫ Z p by Finset.induction on S using indepFun_finset
  have hprod_int : ∀ T : Finset (ℕ × ℕ),
      ∫ ω : GaussSpace, ∏ p ∈ T, Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I) ∂gaussMeasure =
        ∏ p ∈ T, ∫ ω : GaussSpace, Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I) ∂gaussMeasure := by
    intro T
    classical
    induction T using Finset.induction with
    | empty => simp [probReal_univ]
    | insert a T ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hdisj : Disjoint ({a} : Finset (ℕ × ℕ)) T := Finset.disjoint_singleton_left.mpr ha
      have hind_pair := hind_exp.indepFun_finset {a} T hdisj (fun p =>
        Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul (measurable_pi_apply p))).mul measurable_const))
      have hind_f : IndepFun (fun ω : GaussSpace => Complex.exp (((w a * ω a : ℝ) : ℂ) * Complex.I))
          (fun ω : GaussSpace => ∏ p ∈ T, Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I)) gaussMeasure := by
        have h1 : (fun ω : GaussSpace => Complex.exp (((w a * ω a : ℝ) : ℂ) * Complex.I)) =
            (fun y : ({a} : Finset (ℕ × ℕ)) → ℂ => y ⟨a, Finset.mem_singleton_self a⟩) ∘
              (fun ω (p : ({a} : Finset (ℕ × ℕ))) => Complex.exp (((w p.1 * ω p.1 : ℝ) : ℂ) * Complex.I)) := rfl
        have h2 : (fun ω : GaussSpace => ∏ p ∈ T, Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I)) =
            (fun y : T → ℂ => ∏ p : T, y p) ∘
              (fun ω (p : T) => Complex.exp (((w p.1 * ω p.1 : ℝ) : ℂ) * Complex.I)) := by
          ext ω; exact (Finset.prod_coe_sort T (fun p => Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I))).symm
        rw [h1, h2]
        exact hind_pair.comp (measurable_pi_apply _)
          (Finset.measurable_prod Finset.univ fun p _ => measurable_pi_apply p)
      have hmul := hind_f.integral_mul_eq_mul_integral
        (hint_each a).aestronglyMeasurable
        (Finset.measurable_prod T fun p _ =>
          Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul (measurable_pi_apply p))).mul measurable_const)).aestronglyMeasurable
      change ∫ (x : GaussSpace), ((fun ω : GaussSpace => Complex.exp (((w a * ω a : ℝ) : ℂ) * Complex.I)) *
        fun ω : GaussSpace => ∏ p ∈ T, Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I)) x ∂gaussMeasure = _
      rw [hmul, ih]
  rw [hprod_int S]
  have heach : ∀ p ∈ S,
      ∫ ω : GaussSpace, Complex.exp (((w p * ω p : ℝ) : ℂ) * Complex.I) ∂gaussMeasure =
        Complex.exp (((-(w p ^ (2 : ℕ)) / 2 : ℝ) : ℂ)) := by
    intro p _
    have hmap : gaussMeasure.map (fun ω : GaussSpace => ω p) = gaussianReal 0 1 := by
      unfold gaussMeasure; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ => gaussianReal 0 1) p
    have hch := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (w p)
    rw [charFun_apply_real, ← hmap] at hch
    have h1 := integral_map (μ := gaussMeasure) (measurable_pi_apply p).aemeasurable
      (f := fun x : ℝ => Complex.exp ((w p : ℂ) * (x : ℂ) * Complex.I)) (by fun_prop)
    rw [h1] at hch
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_ofNat, NNReal.coe_one, neg_div] using hch
  rw [Finset.prod_congr rfl heach, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_ofNat, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]

/-- Existence of `CriticalLaw α ν` for all `α ≥ 2` (standard Brownian motion via Lévy-Ciesielski). -/
theorem exists_criticalLaw_gaussian {α : ℝ} (hα : 2 ≤ α) :
    ∃ ν : Measure Path, CriticalLaw α ν := by
  haveI : IsProbabilityMeasure gaussMeasure := isProbabilityMeasure_gaussMeasure
  refine ⟨gaussMeasure.map stitchedBM, criticalLaw_of_jointCharFun ?_ ?_ ?_⟩
  · -- Measurability of ω ↦ stitchedBM ω q
    intro q
    unfold stitchedBM
    split_ifs
    · exact measurable_const
    · have h1 : Measurable (fun ω : GaussSpace => ∑ m ∈ Finset.range (Nat.floor (q : ℝ)), ω (m, 0)) :=
        Finset.measurable_sum _ fun m _ => measurable_pi_apply _
      have h2 : Measurable (fun ω : GaussSpace => ω (Nat.floor (q : ℝ), 0) * schauder0 ((q : ℝ) - (Nat.floor (q : ℝ) : ℝ))) :=
        (measurable_pi_apply _).mul measurable_const
      have h3 : Measurable (fun ω : GaussSpace => ∑' l : ℕ, unitBMLevel (Nat.floor (q : ℝ)) l ω ((q : ℝ) - (Nat.floor (q : ℝ) : ℝ))) := by
        refine Measurable.tsum fun l => ?_
        unfold unitBMLevel
        exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).mul measurable_const
      exact (h1.add h2).add h3
  · -- Almost surely stitchedBM ω 0 = 0 and bounded on [0, 1] ∩ ℚ
    filter_upwards [gauss_level_summable_ae] with ω hω
    refine ⟨by simp [stitchedBM], ?_⟩
    obtain ⟨B, hB_summ, hB_le⟩ := hω 0
    refine ⟨|ω (0, 0)| + ∑' l : ℕ, B l, ?_⟩
    rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
    by_cases hq_zero : q ≤ 0
    · simp only [stitchedBM, hq_zero, ↓reduceIte]
      have hB_nn : ∀ l, 0 ≤ B l := fun l => (abs_nonneg _).trans (hB_le l 0)
      exact add_nonneg (abs_nonneg _) (tsum_nonneg hB_nn)
    · push Not at hq_zero
      by_cases hq_one : q = 1
      · subst hq_one
        have hfl : Nat.floor (1 : ℝ) = 1 := by norm_num
        have hzero_s0 : schauder0 0 = 0 := by simp [schauder0]
        have hzero_sl : ∀ l, unitBMLevel 1 l ω 0 = 0 := fun l => by
          unfold unitBMLevel schauderLevel
          refine Finset.sum_eq_zero fun k _ => ?_
          have hle : (1 / ((2 ^ (l + 1) : ℕ) : ℝ)) - |(0 : ℝ) - (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)| ≤ 0 := by
            rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
            have : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ ((2 ^ (l + 1) : ℕ) : ℝ))
            linarith
          rw [max_eq_left hle, mul_zero, mul_zero]
        have hst1 : stitchedBM ω 1 = ω (0, 0) := by
          unfold stitchedBM
          rw [if_neg (by norm_num : ¬ ((1 : ℚ) ≤ 0))]
          simp only [Rat.cast_one, hfl, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
            sub_self, hzero_s0, mul_zero, add_zero, hzero_sl, tsum_zero]
        rw [hst1]
        have hB_nn : ∀ l, 0 ≤ B l := fun l => (abs_nonneg _).trans (hB_le l 0)
        have hB_tsum : 0 ≤ ∑' l : ℕ, B l := tsum_nonneg hB_nn
        linarith [le_abs_self (ω (0, 0))]
      · have hq_lt1 : (q : ℝ) < 1 := by exact_mod_cast lt_of_le_of_ne hq1 hq_one
        have hfl : Nat.floor (q : ℝ) = 0 := Nat.floor_eq_zero.mpr hq_lt1
        simp only [stitchedBM, show ¬ (q ≤ 0) from not_le.mpr hq_zero, ↓reduceIte, hfl,
          Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, zero_add]
        have hs0 : |schauder0 (q : ℝ)| ≤ 1 := by
          unfold schauder0
          have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
          rw [min_eq_right hq_lt1.le, max_eq_right hq0', abs_of_nonneg hq0']
          exact hq_lt1.le
        have h1 : ω (0, 0) * schauder0 (q : ℝ) ≤ |ω (0, 0)| := by
          calc
            ω (0, 0) * schauder0 (q : ℝ) ≤ |ω (0, 0) * schauder0 (q : ℝ)| := le_abs_self _
            _ = |ω (0, 0)| * |schauder0 (q : ℝ)| := abs_mul _ _
            _ ≤ |ω (0, 0)| * 1 := mul_le_mul_of_nonneg_left hs0 (abs_nonneg _)
            _ = |ω (0, 0)| := mul_one _
        have h2 : ∑' l : ℕ, unitBMLevel 0 l ω (q : ℝ) ≤ ∑' l : ℕ, B l := by
          have hsumm_u : Summable (fun l => unitBMLevel 0 l ω (q : ℝ)) :=
            Summable.of_norm_bounded hB_summ fun l => by rw [Real.norm_eq_abs]; exact hB_le l (q : ℝ)
          exact hsumm_u.tsum_le_tsum (fun l => (le_abs_self _).trans (hB_le l (q : ℝ))) hB_summ
        linarith
  · -- Joint characteristic function of finite disjoint increments
    intro n a ha_mono ha0 t
    -- Limit of finite level-N approximations stitchedBM_N N via dominated convergence!
    have hlim_pt : ∀ᵐ ω ∂gaussMeasure,
        Tendsto (fun N : ℕ => Complex.exp (((∑ i : Fin n, t i * (stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (Complex.exp (((∑ i : Fin n, t i * (stitchedBM ω (a i.succ) - stitchedBM ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I))) := by
      filter_upwards [gauss_level_summable_ae] with ω hω
      have hconv_q : ∀ q : ℚ, Tendsto (fun N : ℕ => stitchedBM_N N ω q) atTop (𝓝 (stitchedBM ω q)) := by
        intro q
        unfold stitchedBM_N stitchedBM
        split_ifs
        · exact tendsto_const_nhds
        · obtain ⟨B, hB_summ, hB_le⟩ := hω (Nat.floor (q : ℝ))
          have hsumm : Summable (fun l => unitBMLevel (Nat.floor (q : ℝ)) l ω ((q : ℝ) - (Nat.floor (q : ℝ) : ℝ))) :=
            Summable.of_norm_bounded hB_summ fun l => by rw [Real.norm_eq_abs]; exact hB_le l _
          exact tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat
      have hsum_tend : Tendsto (fun N : ℕ => ∑ i : Fin n, t i * (stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc)))
          atTop (𝓝 (∑ i : Fin n, t i * (stitchedBM ω (a i.succ) - stitchedBM ω (a i.castSucc)))) :=
        tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_const_nhds.mul ((hconv_q (a i.succ)).sub (hconv_q (a i.castSucc)))
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).tendsto _ |>.comp hsum_tend
    -- Express stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc) block-by-block on m < K
    set K : ℕ := Nat.floor ((a (Fin.last n) : ℚ) : ℝ) + 1
    have ha_lt_K : ∀ j : Fin (n + 1), (a j : ℝ) < (K : ℝ) := fun j => by
      have hle : (a j : ℝ) ≤ (a (Fin.last n) : ℝ) := by exact_mod_cast ha_mono.monotone (Fin.le_last j)
      have hlt : (a (Fin.last n) : ℝ) < (Nat.floor ((a (Fin.last n) : ℚ) : ℝ) : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp only [K]; push_cast; linarith
    -- For ANY q ≥ 0 with q < K, stitchedBM_N N ω q = ∑ m < K, (ω (m, 0) * schauder0 (q - m) + ∑ l < N, unitBMLevel m l ω (q - m))!
    have hblock_repr : ∀ (N : ℕ) (ω : GaussSpace) (q : ℚ), 0 ≤ q → (q : ℝ) < (K : ℝ) →
        stitchedBM_N N ω q =
          ∑ m ∈ Finset.range K, (ω (m, 0) * schauder0 ((q : ℝ) - (m : ℝ)) +
            ∑ l ∈ Finset.range N, unitBMLevel m l ω ((q : ℝ) - (m : ℝ))) := by
      intro N ω q hq0 hqK
      have hs_zero_le : ∀ (m l : ℕ) (x : ℝ), x ≤ 0 → unitBMLevel m l ω x = 0 := fun m l x hx => by
        unfold unitBMLevel schauderLevel
        refine Finset.sum_eq_zero fun k _ => ?_
        have hpos_mid : 0 < (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ) := by positivity
        have hle : (1 / ((2 ^ (l + 1) : ℕ) : ℝ)) - |x - (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)| ≤ 0 := by
          rw [abs_of_nonpos (by linarith)]
          have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((2 ^ (l + 1) : ℕ) : ℝ))
          linarith
        rw [max_eq_left hle, mul_zero, mul_zero]
      have hs_zero_ge : ∀ (m l : ℕ) (x : ℝ), 1 ≤ x → unitBMLevel m l ω x = 0 := fun m l x hx => by
        unfold unitBMLevel schauderLevel
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k < 2 ^ l := Finset.mem_range.mp hk
        have hmid_le : (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ) ≤ 1 - 1 / ((2 ^ (l + 1) : ℕ) : ℝ) := by
          have h2l : (0 : ℝ) < ((2 ^ (l + 1) : ℕ) : ℝ) := by positivity
          have hnum : (2 * (k : ℝ) + 1) + 1 ≤ ((2 ^ (l + 1) : ℕ) : ℝ) := by
            have : 2 * k + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
            exact_mod_cast this
          have hdiv := div_le_div_of_nonneg_right hnum h2l.le
          rw [div_self h2l.ne', add_div] at hdiv
          linarith
        have hle : (1 / ((2 ^ (l + 1) : ℕ) : ℝ)) - |x - (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)| ≤ 0 := by
          rw [abs_of_nonneg (by linarith [show (0 : ℝ) < 1 / ((2 ^ (l + 1) : ℕ) : ℝ) by positivity])]
          linarith
        rw [max_eq_left hle, mul_zero, mul_zero]
      by_cases hq_eq0 : q = 0
      · subst hq_eq0
        simp only [stitchedBM_N, le_refl, ↓reduceIte, Rat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        have h0 : (0 : ℝ) - (m : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hs0 : schauder0 ((0 : ℝ) - (m : ℝ)) = 0 := by
          unfold schauder0; rw [min_eq_right (by linarith), max_eq_left h0]
        rw [hs0, mul_zero, zero_add, Finset.sum_eq_zero fun l _ => hs_zero_le m l _ h0]
      · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_eq0)
        simp only [stitchedBM_N, show ¬ (q ≤ 0) from not_le.mpr hq_pos, ↓reduceIte]
        set M : ℕ := Nat.floor (q : ℝ)
        have hM_lt_K : M < K := by
          have h1 : (M : ℝ) ≤ (q : ℝ) := Nat.floor_le (by exact_mod_cast hq0)
          exact_mod_cast lt_of_le_of_lt h1 hqK
        have hsplit_K : Finset.range K = Finset.range M ∪ {M} ∪ Finset.Ico (M + 1) K := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.range M) {M} := by simp
        have hd2 : Disjoint (Finset.range M ∪ {M}) (Finset.Ico (M + 1) K) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
        rw [hsplit_K, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have hlow : ∑ m ∈ Finset.range M, (ω (m, 0) * schauder0 ((q : ℝ) - (m : ℝ)) +
            ∑ l ∈ Finset.range N, unitBMLevel m l ω ((q : ℝ) - (m : ℝ))) =
            ∑ m ∈ Finset.range M, ω (m, 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : (m : ℝ) + 1 ≤ (q : ℝ) := by
            have : m + 1 ≤ M := Finset.mem_range.mp hm
            have h1 : ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
            have h2 : (M : ℝ) ≤ (q : ℝ) := Nat.floor_le (by exact_mod_cast hq0)
            push_cast at h1; linarith
          have hge1 : 1 ≤ (q : ℝ) - (m : ℝ) := by linarith
          have hs0 : schauder0 ((q : ℝ) - (m : ℝ)) = 1 := by
            unfold schauder0; rw [min_eq_left hge1, max_eq_right zero_le_one]
          rw [hs0, mul_one, Finset.sum_eq_zero fun l _ => hs_zero_ge m l _ hge1, add_zero]
        have hhi : ∑ m ∈ Finset.Ico (M + 1) K, (ω (m, 0) * schauder0 ((q : ℝ) - (m : ℝ)) +
            ∑ l ∈ Finset.range N, unitBMLevel m l ω ((q : ℝ) - (m : ℝ))) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have hle0 : (q : ℝ) - (m : ℝ) ≤ 0 := by
            have h1 : M + 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have h2 : (q : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
            have h3 : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
            push_cast at h3; linarith
          have hs0 : schauder0 ((q : ℝ) - (m : ℝ)) = 0 := by
            unfold schauder0; rw [min_eq_right (by linarith), max_eq_left hle0]
          rw [hs0, mul_zero, zero_add, Finset.sum_eq_zero fun l _ => hs_zero_le m l _ hle0]
        rw [hlow, hhi, add_zero, add_assoc]
    -- Compute the exact level-N joint characteristic function via gaussMeasure_charFun_finset!
    let a_cl (m : ℕ) (i : Fin n) : ℝ := max 0 (min 1 ((a i.castSucc : ℝ) - (m : ℝ)))
    let b_cl (m : ℕ) (i : Fin n) : ℝ := max 0 (min 1 ((a i.succ : ℝ) - (m : ℝ)))
    let var_N (N : ℕ) : ℝ :=
      ∑ m ∈ Finset.range K,
        ((∑ i : Fin n, t i * (schauder0 (b_cl m i) - schauder0 (a_cl m i))) ^ (2 : ℕ) +
         ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l),
           (∑ i : Fin n, t i * (schauderLevel l k (b_cl m i) - schauderLevel l k (a_cl m i))) ^ (2 : ℕ))
    have hchar_N : ∀ N : ℕ,
        ∫ ω : GaussSpace, Complex.exp (((∑ i : Fin n, t i * (stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I) ∂gaussMeasure =
          Complex.exp (((-(var_N N) / 2 : ℝ) : ℂ)) := by
      intro N
      let S : Finset (ℕ × ℕ) := (Finset.range K) ×ˢ (Finset.range (2 ^ N))
      let w : (ℕ × ℕ) → ℝ := fun p =>
        if p.2 = 0 then ∑ i : Fin n, t i * (schauder0 (b_cl p.1 i) - schauder0 (a_cl p.1 i))
        else
          let l := Nat.log 2 p.2
          let k := p.2 - 2 ^ l
          ∑ i : Fin n, t i * (schauderLevel l k (b_cl p.1 i) - schauderLevel l k (a_cl p.1 i))
      -- Helper: schauder0 and schauderLevel agree on x and clamp(x) = max 0 (min 1 x)
      have hs0_cl : ∀ x : ℝ, schauder0 x = schauder0 (max 0 (min 1 x)) := fun x => by
        unfold schauder0
        rcases le_total x 0 with h0 | h0
        · rw [min_eq_right (by linarith), max_eq_left h0, min_eq_right zero_le_one, max_eq_left le_rfl]
        · rcases le_total x 1 with h1 | h1
          · rw [min_eq_right h1, max_eq_right h0, min_eq_right h1, max_eq_right h0]
          · rw [min_eq_left h1, max_eq_right zero_le_one, min_eq_left le_rfl, max_eq_right zero_le_one]
      have hsl_cl : ∀ l k : ℕ, k < 2 ^ l → ∀ x : ℝ, schauderLevel l k x = schauderLevel l k (max 0 (min 1 x)) := by
        intro l k hk x
        unfold schauderLevel
        congr 1
        set c : ℝ := (2 * (k : ℝ) + 1) / ((2 ^ (l + 1) : ℕ) : ℝ)
        set h : ℝ := 1 / ((2 ^ (l + 1) : ℕ) : ℝ)
        have hc_low : h ≤ c := by
          dsimp [h, c]
          exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        have hc_hi : c + h ≤ 1 := by
          dsimp [h, c]
          rw [← add_div, div_le_one (by positivity)]
          have hnat : 2 * k + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
          have h' : (2 * (k : ℝ) + 2) ≤ ((2 ^ (l + 1) : ℕ) : ℝ) := by
            have hcast : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
          linarith
        rcases le_total x 0 with h0 | h0
        · rw [min_eq_right (by linarith), max_eq_left h0]
          rw [max_eq_left (by rw [abs_of_nonpos (by linarith [show 0 < h by positivity])]; linarith),
            max_eq_left (by rw [zero_sub, abs_neg, abs_of_pos (by linarith [show 0 < h by positivity])]; linarith)]
        · rcases le_total x 1 with h1 | h1
          · rw [min_eq_right h1, max_eq_right h0]
          · rw [min_eq_left h1, max_eq_right zero_le_one]
            rw [max_eq_left (by rw [abs_of_nonneg (by linarith [show 0 < h by positivity])]; linarith),
              max_eq_left (by rw [abs_of_nonneg (by linarith [show 0 < h by positivity])]; linarith)]
      -- Split range (2^N) into {0} and ⋃_{l < N} {2^l + k | k < 2^l}
      have hrange_split : ∀ (f : ℕ → ℝ),
          ∑ j ∈ Finset.range (2 ^ N), f j =
            f 0 + ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l), f (2 ^ l + k) := by
        intro f
        induction N with
        | zero => simp
        | succ M ih =>
          have hsplit : Finset.range (2 ^ (M + 1)) = Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; rw [pow_succ]; omega
          have hdisj : Disjoint (Finset.range (2 ^ M)) (Finset.Ico (2 ^ M) (2 ^ (M + 1))) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ, add_assoc]
          congr 2
          refine Finset.sum_bij (fun j _ => j - 2 ^ M) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; rw [pow_succ] at hj; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            refine ⟨2 ^ M + k, ?_, by omega⟩
            simp only [Finset.mem_Ico]; rw [pow_succ]; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
      have hlog_id : ∀ l k : ℕ, k < 2 ^ l → Nat.log 2 (2 ^ l + k) = l := fun l k hk => by
        refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) (by omega))
        exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega))
      -- Verify ∑ i, t i * (stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc)) = ∑ p ∈ S, w p * ω p
      have hlin_eq : ∀ ω : GaussSpace,
          ∑ i : Fin n, t i * (stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc)) =
            ∑ p ∈ S, w p * ω p := by
        intro ω
        have hstep1 : ∑ i : Fin n, t i * (stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc)) =
            ∑ m ∈ Finset.range K,
              ((∑ i : Fin n, t i * (schauder0 (b_cl m i) - schauder0 (a_cl m i))) * ω (m, 0) +
               ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l),
                 (∑ i : Fin n, t i * (schauderLevel l k (b_cl m i) - schauderLevel l k (a_cl m i))) * ω (m, 2 ^ l + k)) := by
          have hsub_i : ∀ i : Fin n,
              stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc) =
                ∑ m ∈ Finset.range K,
                  (ω (m, 0) * (schauder0 (b_cl m i) - schauder0 (a_cl m i)) +
                   ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l),
                     ω (m, 2 ^ l + k) * (schauderLevel l k (b_cl m i) - schauderLevel l k (a_cl m i))) := by
            intro i
            have h0c : 0 ≤ a i.castSucc := ha0.trans (ha_mono.monotone (Fin.zero_le _))
            have h0s : 0 ≤ a i.succ := ha0.trans (ha_mono.monotone (Fin.zero_le _))
            rw [hblock_repr N ω (a i.succ) h0s (ha_lt_K i.succ),
              hblock_repr N ω (a i.castSucc) h0c (ha_lt_K i.castSucc), ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hs0_cl ((a i.succ : ℝ) - m), hs0_cl ((a i.castSucc : ℝ) - m)]
            have hu : (∑ l ∈ Finset.range N, unitBMLevel m l ω ((a i.succ : ℝ) - m)) -
                (∑ l ∈ Finset.range N, unitBMLevel m l ω ((a i.castSucc : ℝ) - m)) =
                ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l),
                  ω (m, 2 ^ l + k) * (schauderLevel l k (b_cl m i) - schauderLevel l k (a_cl m i)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              unfold unitBMLevel
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [hsl_cl l k (Finset.mem_range.mp hk) ((a i.succ : ℝ) - m),
                hsl_cl l k (Finset.mem_range.mp hk) ((a i.castSucc : ℝ) - m), ← mul_sub]
            linarith
          simp_rw [hsub_i, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hstep1]
        dsimp only [S]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hrange_split (fun j => w (m, j) * ω (m, j))]
        congr 1
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k hk => ?_
        have hne0 : 2 ^ l + k ≠ 0 := by have := pow_pos (by norm_num : 0 < 2) l; omega
        have hlg := hlog_id l k (Finset.mem_range.mp hk)
        simp only [w, hne0, ↓reduceIte, hlg, Nat.add_sub_cancel_left]
      have hvar_eq : ∑ p ∈ S, w p ^ (2 : ℕ) = var_N N := by
        dsimp only [S, var_N]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hrange_split (fun j => w (m, j) ^ (2 : ℕ))]
        congr 1
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k hk => ?_
        have hne0 : 2 ^ l + k ≠ 0 := by have := pow_pos (by norm_num : 0 < 2) l; omega
        have hlg := hlog_id l k (Finset.mem_range.mp hk)
        simp only [w, hne0, ↓reduceIte, hlg, Nat.add_sub_cancel_left]
      simp_rw [hlin_eq]
      rw [gaussMeasure_charFun_finset S w, hvar_eq]
    -- Show var_N N → ∑ i, t_i^2 * (a_{i+1} - a_i) using schauder_parseval_tendsto on each block m < K
    have hvar_lim : Tendsto var_N atTop (𝓝 (∑ i : Fin n, t i ^ (2 : ℕ) * ((a i.succ - a i.castSucc : ℚ) : ℝ))) := by
      have hblock_lim : ∀ m ∈ Finset.range K,
          Tendsto (fun N =>
            (∑ i : Fin n, t i * (schauder0 (b_cl m i) - schauder0 (a_cl m i))) ^ (2 : ℕ) +
            ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ l),
              (∑ i : Fin n, t i * (schauderLevel l k (b_cl m i) - schauderLevel l k (a_cl m i))) ^ (2 : ℕ))
            atTop (𝓝 (∑ i : Fin n, t i ^ (2 : ℕ) * (b_cl m i - a_cl m i))) := by
        intro m _
        refine schauder_parseval_tendsto t (a_cl m) (b_cl m)
          (fun i => le_max_left _ _)
          (fun i => max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right (by exact_mod_cast (ha_mono i.castSucc_lt_succ).le) _)))
          (fun i => max_le zero_le_one (min_le_left _ _))
          (fun r₁ r₂ hne => ?_)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left
          have hle : (a r₁.succ : ℝ) ≤ (a r₂.castSucc : ℝ) := by
            have : r₁.succ ≤ r₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
            exact_mod_cast ha_mono.monotone this
          exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hle _))
        · right
          have hle : (a r₂.succ : ℝ) ≤ (a r₁.castSucc : ℝ) := by
            have : r₂.succ ≤ r₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
            exact_mod_cast ha_mono.monotone this
          exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hle _))
      have hsum_lim := tendsto_finsetSum (Finset.range K) hblock_lim
      have htot_eq : ∑ m ∈ Finset.range K, ∑ i : Fin n, t i ^ (2 : ℕ) * (b_cl m i - a_cl m i) =
          ∑ i : Fin n, t i ^ (2 : ℕ) * ((a i.succ - a i.castSucc : ℚ) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hclamp_sum : ∀ (M : ℕ) (y : ℝ), 0 ≤ y → y ≤ (M : ℝ) →
            ∑ m ∈ Finset.range M, max 0 (min 1 (y - (m : ℝ))) = y := by
          intro M
          induction M with
          | zero => intro y hy0 hyK; simp only [Nat.cast_zero] at hyK; simp; linarith
          | succ M ih =>
            intro y hy0 hyK
            rw [Finset.sum_range_succ]
            by_cases hyM : y ≤ (M : ℝ)
            · have hlast : max 0 (min 1 (y - (M : ℝ))) = 0 := by
                rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              rw [hlast, add_zero]
              exact ih y hy0 hyM
            · push Not at hyM
              have hlow : ∀ m ∈ Finset.range M, max 0 (min 1 (y - (m : ℝ))) = 1 := fun m hm => by
                have hm1 : (m : ℝ) + 1 ≤ (M : ℝ) := by
                  have : m + 1 ≤ M := Finset.mem_range.mp hm
                  exact_mod_cast this
                rw [min_eq_left (by linarith), max_eq_right zero_le_one]
              rw [Finset.sum_congr rfl hlow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              have hlast : max 0 (min 1 (y - (M : ℝ))) = y - (M : ℝ) := by
                push_cast at hyK
                rw [min_eq_right (by linarith), max_eq_right (by linarith)]
              rw [hlast]; ring
        rw [Finset.sum_sub_distrib,
          hclamp_sum K (a i.succ : ℝ) (by exact_mod_cast ha0.trans (ha_mono.monotone (Fin.zero_le _))) (ha_lt_K i.succ).le,
          hclamp_sum K (a i.castSucc : ℝ) (by exact_mod_cast ha0.trans (ha_mono.monotone (Fin.zero_le _))) (ha_lt_K i.castSucc).le,
          Rat.cast_sub]
      rwa [htot_eq] at hsum_lim
    -- Dominated convergence on the LHS + continuity on the RHS
    have hlim_lhs : Tendsto (fun N : ℕ =>
        ∫ ω : GaussSpace, Complex.exp (((∑ i : Fin n, t i * (stitchedBM_N N ω (a i.succ) - stitchedBM_N N ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I) ∂gaussMeasure)
        atTop (𝓝 (∫ ω : GaussSpace, Complex.exp (((∑ i : Fin n, t i * (stitchedBM ω (a i.succ) - stitchedBM ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I) ∂gaussMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1)
        (fun N => ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I]) hlim_pt
      intro N
      have hbmN_meas : ∀ q : ℚ, Measurable (fun ω : GaussSpace => stitchedBM_N N ω q) := fun q => by
        unfold stitchedBM_N; split_ifs
        · exact measurable_const
        · dsimp only
          have h1 : Measurable (fun ω : GaussSpace => ∑ m ∈ Finset.range (Nat.floor (q : ℝ)), ω (m, 0)) :=
            Finset.measurable_sum _ fun m _ => measurable_pi_apply _
          have h2 : Measurable (fun ω : GaussSpace => ω (Nat.floor (q : ℝ), 0) * schauder0 ((q : ℝ) - (Nat.floor (q : ℝ) : ℝ))) :=
            (measurable_pi_apply _).mul measurable_const
          have h3 : Measurable (fun ω : GaussSpace => ∑ l ∈ Finset.range N, unitBMLevel (Nat.floor (q : ℝ)) l ω ((q : ℝ) - (Nat.floor (q : ℝ) : ℝ))) :=
            Finset.measurable_sum _ fun l _ => by
              unfold unitBMLevel
              exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).mul measurable_const
          exact (h1.add h2).add h3
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ =>
            measurable_const.mul ((hbmN_meas _).sub (hbmN_meas _)))).mul measurable_const)).aestronglyMeasurable
    have hlim_rhs : Tendsto (fun N : ℕ =>
        Complex.exp (((-(var_N N) / 2 : ℝ) : ℂ))) atTop
        (𝓝 (∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) * characteristicExponent α (t i)))) := by
      have hcont : Tendsto (fun N : ℕ => Complex.exp (((-(var_N N) / 2 : ℝ) : ℂ))) atTop
          (𝓝 (Complex.exp (((-(∑ i : Fin n, t i ^ (2 : ℕ) * ((a i.succ - a i.castSucc : ℚ) : ℝ)) / 2 : ℝ) : ℂ)))) :=
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_neg.div_const 2))).tendsto _ |>.comp hvar_lim
      have heq_prod : Complex.exp (((-(∑ i : Fin n, t i ^ (2 : ℕ) * ((a i.succ - a i.castSucc : ℚ) : ℝ)) / 2 : ℝ) : ℂ)) =
          ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) * characteristicExponent α (t i)) := by
        rw [← Complex.exp_sum]
        congr 1
        simp only [characteristicExponent, if_neg (not_lt.mpr hα), Complex.ofReal_div,
          Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_ofNat, neg_div]
        rw [Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rwa [heq_prod] at hcont
    simp_rw [hchar_N] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs

end GaussianExistence

#print axioms criticalLaw_of_jointCharFun
#print axioms exists_criticalLaw_gaussian

end

end FossHalfLoad
