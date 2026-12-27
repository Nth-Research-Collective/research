import C01.Omega
set_option linter.all false

/-! # Lemma 6: the finite chain extends to a Feller semigroup on `C(Ω)` -/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace C01

namespace Chain

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {J : X → List (ℝ × X)} {G : Set X} {size : X → ℕ} (H : Good J G size)
include H

lemma semi_add_fun {h h' : X → V} (hb : LBdd G size h) (hb' : LBdd G size h') {x : X} (hx : x ∈ G)
    (t : ℝ) : semi J t (fun y => h y + h' y) x = semi J t h x + semi J t h' x := by
  have h1 : LBdd G size fun y => -h' y := fun N => by
    obtain ⟨M, hM⟩ := hb' N; exact ⟨M, fun x hx hN => by rw [norm_neg]; exact hM x hx hN⟩
  have h2 := semi_sub H hb h1 hx t
  have h3 := semi_comp_clm H (-ContinuousLinearMap.id ℝ V) hb' hx t
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply] at h3
  rw [h3] at h2
  simpa using h2

/-- Domination. -/
lemma norm_semi_le_semi {h : X → V} {φ : X → ℝ} (hb : LBdd G size h) (hφ : LBdd G size φ)
    (hh : ∀ x ∈ G, ‖h x‖ ≤ φ x) {x : X} (hx : x ∈ G) {t : ℝ} (ht : 0 ≤ t) :
    ‖semi J t h x‖ ≤ semi J t φ x := by
  have h0 : 0 ≤ semi J t φ x := semi_nonneg H hφ (fun y hy => (norm_nonneg _).trans (hh y hy)) hx ht
  refine NormedSpace.norm_le_dual_bound ℝ _ h0 fun f => ?_
  have hf : ∀ y ∈ G, |f (h y)| ≤ ‖f‖ * φ y := fun y hy =>
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh y hy) (norm_nonneg _))
  have hfb : LBdd G size fun y => f (h y) := fun N => by
    obtain ⟨M, hM⟩ := hb N
    exact ⟨‖f‖ * M, fun y hy hN => (f.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM y hy hN) (norm_nonneg _))⟩
  have hc : ∀ c : ℝ, LBdd G size (fun y => c * φ y) ∧ semi J t (fun y => c * φ y) x = c * semi J t φ x := by
    intro c
    refine ⟨fun N => ?_, by simpa using semi_comp_clm H (c • ContinuousLinearMap.id ℝ ℝ) hφ hx t⟩
    obtain ⟨M, hM⟩ := hφ N
    exact ⟨|c| * M, fun y hy hN => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM y hy hN) (abs_nonneg _)⟩
  rw [← semi_comp_clm H f hb hx, Real.norm_eq_abs, abs_le, mul_comm]
  constructor
  · rw [← neg_mul, ← (hc _).2]
    exact semi_mono H (hc _).1 hfb (fun y hy => by rw [neg_mul]; exact (abs_le.1 (hf y hy)).1) hx ht
  · rw [← (hc _).2]
    exact semi_mono H hfb (hc _).1 (fun y hy => (abs_le.1 (hf y hy)).2) hx ht

end Chain

open Tree

variable {𝕜 : Type} [RCLike 𝕜]

lemma onTrees_pt (h : C(Omega, 𝕜)) {u : Tree} (hu : u.Admissible) : onTrees h u = h (pt u hu) := by
  rw [onTrees, dif_pos (code_mem hu)]; rfl

lemma norm_onTrees_le (h : C(Omega, 𝕜)) (u : Tree) : ‖onTrees h u‖ ≤ ‖h‖ := by
  rw [onTrees]; split_ifs with hu
  · exact h.norm_coe_le_norm _
  · simp

lemma lbdd_onTrees (h : C(Omega, 𝕜)) (G : Set Tree) : Chain.LBdd G size (onTrees h) :=
  Chain.LBdd.of_le fun u _ => norm_onTrees_le h u

lemma tc_onTrees {ι : Type*} {l : Filter ι} [NeBot l] (h : C(Omega, 𝕜)) : TC l (onTrees h) := by
  intro v g hg hg'
  have hv := hg.admissible hg'
  have h1 : Tendsto (fun q => (g q).code) l (𝓝 v.code) := tendsto_pi_nhds.2 fun i => hg.code hg' i
  have h2 : ContinuousOn (fun x => open Classical in if hx : x ∈ Omega then h ⟨x, hx⟩ else 0) Omega := by
    rw [continuousOn_iff_continuous_restrict]
    convert h.continuous using 1
    funext x; simp [Set.restrict]
  exact (h2 v.code (code_mem hv)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h1, hg'.mono fun q hq => code_mem hq⟩)

lemma expectation_congr (h : C(Omega, 𝕜)) {u v : Tree} (hu : u.Admissible) (hv : v.Admissible)
    (huv : u.code = v.code) (t : ℝ) : expectation t (onTrees h) u = expectation t (onTrees h) v :=
  expectation_congr_code (H := fun x => open Classical in if hx : x ∈ Omega then h ⟨x, hx⟩ else 0) hu hv huv t

/-- The tree of the restriction of `u` to `J`. -/
def tr (J : Finset ℕ+) (u : Omega) : Tree := (exists_tree u.2 J).choose

lemma tr_adm (J : Finset ℕ+) (u : Omega) : (tr J u).Admissible := (exists_tree u.2 J).choose_spec.1

lemma tr_code (J : Finset ℕ+) (u : Omega) : (tr J u).code = restrictCode J u :=
  (exists_tree u.2 J).choose_spec.2

lemma tr_support (J : Finset ℕ+) (u : Omega) : (tr J u).support ⊆ J :=
  support_subset_iff.2 fun i hi => by rw [tr_code, restrictCode_apply_not hi]

/-- The expectation of `h` from the restriction of `u` to `J`. -/
def Gf (J : Finset ℕ+) (t : ℝ) (h : C(Omega, 𝕜)) (u : Omega) : 𝕜 := expectation t (onTrees h) (tr J u)

lemma good_support (S : Set ℕ+) : Chain.Good (jumps 0) {u | u.Admissible ∧ u.support ⊆ S} size where
  nonneg u hu := good.nonneg u hu.1
  mem u hu q hq := ⟨good.mem u hu.1 q hq, (jumps_spec u 0 hu.1 q hq).2.1.1.trans hu.2⟩
  lt u hu := good.lt u hu.1
  total u hu := good.total u hu.1

/-- A continuous function changes little under the deletion of coordinates with small `|F_i|`. -/
lemma key_ineq (h : C(Omega, 𝕜)) (J J' : Finset ℕ+) (hJ : J' ⊆ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Omega,
      ‖h (restr J v) - h (restr J' v)‖ ≤ ε + ∑ i ∈ J \ J', C * |coordF i v| := by
  set f : Omega → ℝ := fun v => ‖h (restr J v) - h (restr J' v)‖ with hf
  have hfc : Continuous f :=
    ((h.continuous.comp (continuous_restr J)).sub (h.continuous.comp (continuous_restr J'))).norm
  set S : Omega → ℝ := fun v => ∑ i ∈ J \ J', |coordF i v| with hS
  have hSc : Continuous S := continuous_finset_sum _ fun i _ => (continuous_coordF i).abs
  have hK : IsCompact {v | ε ≤ f v} := (isClosed_le continuous_const hfc).isCompact
  rcases eq_empty_or_nonempty {v | ε ≤ f v} with h0 | h0
  · refine ⟨0, le_rfl, fun v => ?_⟩
    have : v ∉ {v | ε ≤ f v} := by rw [h0]; simp
    simpa using (not_le.1 this).le
  · obtain ⟨v0, hv0, hmin⟩ := hK.exists_isMinOn h0 hSc.continuousOn
    have hpos : 0 < S v0 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => abs_nonneg _) fun h1 => ?_
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h1.symm
      have h3 : restr J v0 = restr J' v0 := by
        refine Subtype.ext (funext fun i => ?_)
        change restrictCode J v0 i = restrictCode J' v0 i
        by_cases hi : i ∈ J
        · by_cases hi' : i ∈ J'
          · rw [restrictCode_apply hi, restrictCode_apply hi']
          · rw [restrictCode_apply hi, restrictCode_apply_not hi', ← coordF_eq_zero_iff, ← abs_eq_zero]
            exact h2 i (Finset.mem_sdiff.2 ⟨hi, hi'⟩)
        · rw [restrictCode_apply_not hi, restrictCode_apply_not fun h => hi (hJ h)]
      have : f v0 = 0 := by simp [hf, h3]
      rw [mem_setOf_eq, this] at hv0; linarith
    refine ⟨2 * ‖h‖ / S v0, by positivity, fun v => ?_⟩
    rw [← Finset.mul_sum]
    by_cases hv : ε ≤ f v
    · have h1 : S v0 ≤ S v := hmin hv
      have h2 : f v ≤ 2 * ‖h‖ := (norm_sub_le _ _).trans
        (by linarith [h.norm_coe_le_norm (restr J v), h.norm_coe_le_norm (restr J' v)])
      have h3 : 2 * ‖h‖ ≤ 2 * ‖h‖ / S v0 * S v := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      change f v ≤ ε + 2 * ‖h‖ / S v0 * S v
      linarith
    · have : 0 ≤ 2 * ‖h‖ / S v0 * S v :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)
      change f v ≤ ε + 2 * ‖h‖ / S v0 * S v
      linarith [not_le.1 hv]

lemma lin_sum (S : Finset ℕ+) (C : ℝ) (u : Tree) :
    lin (fun _ k => ∑ i ∈ S, if k = i then C else 0) u =
      ∑ i ∈ S, C * lin (fun _ k => if k = i then (1 : ℝ) else 0) u := by
  induction u with
  | empty => simp [lin]
  | leaf s i => simp [lin]
  | node p n c ih =>
    simp only [lin, ih, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; ring

/-- Step (ii): deletion of the coordinates that are absent in the limit. -/
lemma Gf_sub_le (h : C(Omega, 𝕜)) (J J' : Finset ℕ+) {ε C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ v : Omega, ‖h (restr J v) - h (restr J' v)‖ ≤ ε + ∑ i ∈ J \ J', C * |coordF i v|)
    {t : ℝ} (ht : 0 ≤ t) (u : Omega) :
    ‖Gf J t h u - expectation t (onTrees h) ((tr J u).restrict J')‖ ≤
      ε + ∑ i ∈ J \ J', C * |coordF i u| := by
  have H := good_support (J : Set ℕ+)
  have hw : tr J u ∈ {u : Tree | u.Admissible ∧ u.support ⊆ J} := ⟨tr_adm J u, tr_support J u⟩
  have hb' : Chain.LBdd {u : Tree | u.Admissible ∧ u.support ⊆ J} size
      fun v => onTrees h (v.restrict J') := Chain.LBdd.of_le fun v _ => norm_onTrees_le h _
  rw [← expectation_restrict, Gf, expectation_eq, expectation_eq, ← Chain.semi_sub H (lbdd_onTrees h _) hb' hw]
  set α : Bool → ℕ+ → ℝ := fun _ k => ∑ i ∈ J \ J', if k = i then C else 0 with hα
  have hlin : ∀ v : Tree, v.Admissible → lin α v = ∑ i ∈ J \ J', C * |coordF i v.code| := fun v hv => by
    rw [hα, lin_sum]; exact Finset.sum_congr rfl fun i _ => by rw [abs_coordF_code i hv]
  have hle1 : ∀ (v : Tree) (hv : v.Admissible) (i : ℕ+), |coordF i v.code| ≤ ‖(⟨fun u : Omega => coordF i u, continuous_coordF i⟩ : C(Omega, ℝ))‖ :=
    fun v hv i => (⟨fun u : Omega => coordF i u, continuous_coordF i⟩ : C(Omega, ℝ)).norm_coe_le_norm (pt v hv)
  have hlb : Chain.LBdd {u : Tree | u.Admissible ∧ u.support ⊆ J} size (lin α) := by
    refine Chain.LBdd.of_le (M := ∑ i ∈ J \ J', C * ‖(⟨fun u : Omega => coordF i u, continuous_coordF i⟩ : C(Omega, ℝ))‖)
      fun v hv => ?_
    rw [hlin v hv.1, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg hC (abs_nonneg _))]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle1 v hv.1 i) hC
  have hφ : Chain.LBdd {u : Tree | u.Admissible ∧ u.support ⊆ J} size fun v => ε + lin α v := fun N => by
    obtain ⟨M, hM⟩ := hlb N
    exact ⟨|ε| + M, fun v hv hN => (norm_add_le _ _).trans (add_le_add le_rfl (hM v hv hN))⟩
  refine (Chain.norm_semi_le_semi H (Chain.LBdd.sub H (lbdd_onTrees h _) hb') hφ ?_ hw ht).trans ?_
  · rintro v ⟨hv1, hv2⟩
    have h1 := hv (pt v hv1)
    have h2 : restr J (pt v hv1) = pt v hv1 := Subtype.ext (funext fun i => by
      change restrictCode J v.code i = v.code i
      by_cases hi : i ∈ J
      · rw [restrictCode_apply hi]
      · rw [restrictCode_apply_not hi, (support_subset_iff.1 hv2) i hi])
    have h3 : restr J' (pt v hv1) = pt (v.restrict J') (hv1.restrict _) :=
      Subtype.ext (code_restrict J' hv1).symm
    rw [h2, h3, ← onTrees_pt, ← onTrees_pt] at h1
    rw [hlin v hv1]; exact h1
  · rw [Chain.semi_add_fun H (Chain.LBdd.const ε) hlb hw, Chain.semi_const H ε hw,
      ← expectation_eq, expectation_lin α (tr_adm J u), hlin _ (tr_adm J u), smul_eq_mul]
    have h4 : ∀ i ∈ J \ J', C * |coordF i (tr J u).code| = C * |coordF i u| := fun i hi => by
      rw [coordF, tr_code, restrictCode_apply (Finset.mem_sdiff.1 hi).1, coordF]
    rw [Finset.sum_congr rfl h4]
    have h5 : 0 ≤ ∑ i ∈ J \ J', C * |coordF i u| :=
      Finset.sum_nonneg fun i _ => mul_nonneg hC (abs_nonneg _)
    have h6 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

/-- Step (i): convergence of the part with present words. -/
lemma tendsto_present (h : C(Omega, 𝕜)) (J J' : Finset ℕ+) (hJ : J' ⊆ J) (t0 : ℝ≥0) (u0 : Omega)
    (h1 : ∀ i ∈ J', (u0 : ℕ+ → Letter) i ≠ OnePoint.infty)
    (h2 : ∀ i ∈ J, i ∉ J' → (u0 : ℕ+ → Letter) i = OnePoint.infty) :
    Tendsto (fun x : ℝ≥0 × Omega => expectation (x.1 : ℝ) (onTrees h) ((tr J x.2).restrict J'))
      (𝓝 (t0, u0)) (𝓝 (Gf J t0 h u0)) := by
  rw [tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  have ha : ∀ x : ℝ≥0 × Omega, ((tr J x.2).restrict (J' : Set ℕ+)).Admissible := fun x => (tr_adm J x.2).restrict _
  have hcode : ∀ x : ℝ≥0 × Omega, ∀ i ∈ J', ((tr J x.2).restrict (J' : Set ℕ+)).code i = (x.2 : ℕ+ → Letter) i :=
    fun x i hi => by rw [code_restrict J' (tr_adm J x.2), restrictCode_apply hi, tr_code, restrictCode_apply (hJ hi)]
  obtain ⟨w, hw, hs, hc, hwc⟩ := exists_conv_of_code 𝒰 J' (f := fun x => (tr J x.2).restrict J')
    (x := (u0 : ℕ+ → Letter)) h1
    (Eventually.of_forall fun x => ⟨ha x, by rw [support_restrict]; exact inter_subset_right⟩)
    (fun i hi => by
      have h3 : Tendsto (fun x : ℝ≥0 × Omega => (x.2 : ℕ+ → Letter) i) 𝒰 (𝓝 ((u0 : ℕ+ → Letter) i)) :=
        (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).tendsto (t0, u0)).mono_left h𝒰
      exact h3.congr fun x => (hcode x i hi).symm)
  have h4 : w.code = (tr J u0).code := by
    rw [tr_code]; funext i
    by_cases hi : i ∈ J'
    · rw [hwc i hi, restrictCode_apply (hJ hi)]
    · rw [support_subset_iff.1 hs i hi]
      by_cases hi' : i ∈ J
      · rw [restrictCode_apply hi', h2 i hi' hi]
      · rw [restrictCode_apply_not hi']
  rw [Gf, ← expectation_congr h hw (tr_adm J u0) h4]
  have h5 : Tendsto (fun x : ℝ≥0 × Omega => (x.1 : ℝ)) 𝒰 (𝓝 (t0 : ℝ)) :=
    ((NNReal.continuous_coe.comp continuous_fst).tendsto (t0, u0)).mono_left h𝒰
  refine (expectation_tendsto (tc_onTrees h) (fun u _ => norm_onTrees_le h u) h5 hc
    (Eventually.of_forall fun x => (ha x).normal.1)).congr fun x => ?_
  exact expectation_congr h (ha x).normal.1 (ha x) (code_normal (ha x)) _

theorem continuous_Gf (h : C(Omega, 𝕜)) (J : Finset ℕ+) :
    Continuous fun x : ℝ≥0 × Omega => Gf J x.1 h x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t0, u0⟩
  letI : DecidablePred fun i => (u0 : ℕ+ → Letter) i ≠ OnePoint.infty := Classical.decPred _
  set J' := J.filter fun i => (u0 : ℕ+ → Letter) i ≠ OnePoint.infty with hJ'
  have hJ : J' ⊆ J := Finset.filter_subset _ _
  have h1 := tendsto_present h J J' hJ t0 u0 (fun i hi => (Finset.mem_filter.1 hi).2)
    fun i hi hi' => by by_contra hc; exact hi' (Finset.mem_filter.2 ⟨hi, hc⟩)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC, hv⟩ := key_ineq h J J' hJ (by linarith : 0 < ε / 3)
  have h2 : Tendsto (fun x : ℝ≥0 × Omega => ∑ i ∈ J \ J', C * |coordF i x.2|) (𝓝 (t0, u0)) (𝓝 0) := by
    have h3 : Continuous fun x : ℝ≥0 × Omega => ∑ i ∈ J \ J', C * |coordF i x.2| :=
      continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_coordF i).comp continuous_snd).abs
    have h4 := h3.tendsto (t0, u0)
    rwa [Finset.sum_eq_zero] at h4
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    have : (u0 : ℕ+ → Letter) i = OnePoint.infty := by
      by_contra hc; exact hi2 (Finset.mem_filter.2 ⟨hi1, hc⟩)
    simp [coordF, this]
  filter_upwards [(Metric.tendsto_nhds.1 h1) (ε / 3) (by linarith), h2.eventually (gt_mem_nhds (by linarith : 0 < ε / 3))]
    with x h5 h6
  have h7 := Gf_sub_le h J J' hC hv x.1.2 x.2
  rw [dist_eq_norm] at h5 ⊢
  calc ‖Gf J x.1 h x.2 - Gf J t0 h u0‖ ≤ ‖Gf J x.1 h x.2 - expectation x.1 (onTrees h) ((tr J x.2).restrict J')‖
        + ‖expectation x.1 (onTrees h) ((tr J x.2).restrict J') - Gf J t0 h u0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by
      have h8 : ε / 3 + ∑ i ∈ J \ J', C * |coordF i x.2| + ε / 3 < ε := by linarith
      exact (add_le_add h7 h5.le).trans_lt h8

end C01
