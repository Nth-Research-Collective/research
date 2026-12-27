import C01.Process
set_option linter.all false

/-! # Lemma 12: the statement -/

open Filter Topology Set MeasureTheory
open scoped unitInterval NNReal ComplexOrder

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

lemma eq_of_forall_norm_le {V : Type*} [NormedAddCommGroup V] {a b : V} (h : ∀ ε : ℝ, 0 < ε → ‖a - b‖ ≤ ε) : a = b :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact h ε hε))

/-! ### The empty code is absorbing -/

lemma empty_eq {o : Omega} (ho : IsEmptyCode o) : o = pt .empty trivial := Subtype.ext (funext fun i => ho i)

lemma treeOp_empty (t : ℝ≥0) (g : C(Omega, 𝕜)) {o : Omega} (ho : IsEmptyCode o) : treeOp 𝕜 t g o = g o := by
  rw [empty_eq ho]
  refine (treeOp_pt t g (u := .empty) trivial).trans ?_
  rw [expectation, tsum_eq_single 0]
  · simp [onTrees_pt g (u := .empty) trivial]
  · intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Function.iterate_succ_apply']
    simp [generator, Tree.jumps]

/-! ### The tower of a bisection -/

section Base

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (e : IEmb Y)

lemma extOp_one : e.extOp 𝕜 1 = 1 := by
  ext x
  rw [IEmb.extOp_apply]
  simp

lemma aff_extOp (g : C(Y, 𝕜)) {a b : I} (hab : IsGap (range e) a b) : Aff (e.extOp 𝕜 g) a b := by
  intro x h1 h2
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩, hlt, hn⟩ := hab
  rcases h1.eq_or_lt with rfl | h1
  · simp
  rcases h2.eq_or_lt with rfl | h2
  · simp
  have hl : e.l x = u := e.inj (le_antisymm (by
    by_contra h; exact hn _ ⟨_, rfl⟩ ⟨not_le.1 h, (e.l_le x).trans_lt h2⟩) (e.le_l h1.le))
  have hr : e.r x = v := e.inj (le_antisymm (e.r_le h2.le) (by
    by_contra h; exact hn _ ⟨_, rfl⟩ ⟨h1.trans_le (e.le_r x), not_le.1 h⟩))
  have h3 := e.θ_mul x
  rw [hl, hr] at h3
  rw [IEmb.extOp_emb, IEmb.extOp_emb, IEmb.extOp_apply, hl, hr]
  have h4 : ((e.θ x : ℝ) : 𝕜) * (((e v : ℝ) - e u : ℝ) : 𝕜) = (((x : ℝ) - e u : ℝ) : 𝕜) := by rw [← RCLike.ofReal_mul, h3]
  push_cast at h4 ⊢
  linear_combination (g v - g u) * h4

/-- The first stage: `B A_t (h|_F)`. -/
def baseOp (A : ℝ≥0 → C(Y, 𝕜) →L[𝕜] C(Y, 𝕜)) (t : ℝ≥0) : C(I, 𝕜) →L[𝕜] C(I, 𝕜) :=
  ((e.extOp 𝕜).toContinuousLinearMap.comp (A t)).comp (compOp 𝕜 ⟨e, e.cont⟩)

lemma baseOp_apply (A : ℝ≥0 → C(Y, 𝕜) →L[𝕜] C(Y, 𝕜)) (t : ℝ≥0) (h : C(I, 𝕜)) :
    baseOp e A t h = e.extOp 𝕜 (A t (h.comp ⟨e, e.cont⟩)) := rfl

lemma comp_extOp (g : C(Y, 𝕜)) : (e.extOp 𝕜 g).comp ⟨e, e.cont⟩ = g := ContinuousMap.ext fun y => e.extOp_emb g y

lemma stage_base {A : ℝ≥0 → C(Y, 𝕜) →L[𝕜] C(Y, 𝕜)} (hA : IsMarkovSemigroup A) {o : Y} (ho : ∀ t g, A t g o = g o) :
    Stage (range e) (e o) (baseOp e A) where
  cont h := (e.extOp 𝕜).continuous.comp (hA.continuous _)
  contr t h := by
    rw [baseOp_apply, LinearIsometry.norm_map]
    refine ((A t).le_of_opNorm_le (hA.norm_le t) _).trans ?_
    rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => h.norm_coe_le_norm _
  unital t := by rw [baseOp_apply, show (1 : C(I, 𝕜)).comp ⟨e, e.cont⟩ = 1 from rfl, hA.unital, extOp_one]
  dep t h h' he := by
    rw [baseOp_apply, baseOp_apply, show h.comp ⟨e, e.cont⟩ = h'.comp ⟨e, e.cont⟩ from ContinuousMap.ext fun y => he ⟨y, rfl⟩]
  init h := by rintro _ ⟨y, rfl⟩; rw [baseOp_apply, hA.zero, IEmb.extOp_emb]; rfl
  semi s t h := by rw [baseOp_apply, baseOp_apply, baseOp_apply, comp_extOp, hA.add]; rfl
  mem := ⟨o, rfl⟩
  fix t h := by rw [baseOp_apply, IEmb.extOp_emb, ho]; rfl
  aff a b hab t h := aff_extOp e _ hab

end Base

theorem exists_tower {ι : Omega → I} {y l r : ℕ → I} (hB : IsBisection ι y l r) {A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜)}
    (hA : IsMarkovSemigroup A) {o : Omega} (ho : ∀ t g, A t g o = g o) :
    ∃ S, Tower (range ι) y l r (ι o) S ∧ S 0 = baseOp hB.emb A := by
  have h0 : Stage (stage (range ι) y 0) (ι o) (baseOp hB.emb A) := by rw [stage_zero]; exact stage_base hB.emb hA ho
  have hnext : ∀ m (S : {S : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜) // Stage (stage (range ι) y m) (ι o) S}),
      ∃ S' : {S : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜) // Stage (stage (range ι) y (m + 1)) (ι o) S},
        IsStep S.1 S'.1 (l (m + 1)) (r (m + 1)) (y (m + 1)) (ι o) (2 ^ (m + 1)) := fun m S => by
    obtain ⟨S', hS'⟩ := exists_step S.2 (show (0 : ℝ) ≤ 2 ^ (m + 1) by positivity) (l (m + 1)) (r (m + 1)) (y (m + 1))
    exact ⟨⟨S', by rw [stage_succ]; exact S.2.step (hB.gap' m) (hB.mid' m) (by positivity) hS'⟩, hS'⟩
  choose nxt hn using hnext
  let T : ∀ m, {S : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜) // Stage (stage (range ι) y m) (ι o) S} :=
    fun m => Nat.rec ⟨_, h0⟩ nxt m
  exact ⟨fun m => (T m).1, ⟨hB.gap', hB.mid', hB.filled, fun ε hε => hB.exists_mesh hε, fun ε hε => hB.exists_net hε,
    fun m => (T m).2, fun m => hn m (T m)⟩, rfl⟩

/-! ### Properties of the limit -/

namespace Tower

variable {F : Set I} {y l r : ℕ → I} {o : I} {S : ℕ → ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (H : Tower F y l r o S)
  {P : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (hP : ∀ h, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t, ‖S k t h - P t h‖ ≤ ε)

include H in
lemma stable (m n : ℕ) (t : ℝ≥0) (h : C(I, 𝕜)) : EqOn (S (m + n) t h) (S m t h) (stage F y m) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun x hx => (step_eqOn (H.gap _) (H.mid _) (H.isStep (m + n)) t h
      (stage_mono F y (by omega : m ≤ m + n) hx)).trans (ih hx)

include H hP

lemma limit_eqOn (m : ℕ) (t : ℝ≥0) (h : C(I, 𝕜)) : EqOn (P t h) (S m t h) (stage F y m) := fun x hx => by
  refine (eq_of_forall_norm_le fun ε hε => ?_).symm
  obtain ⟨N, hN⟩ := hP h ε hε
  rw [← H.stable m N t h hx, ← ContinuousMap.sub_apply]
  exact (ContinuousMap.norm_coe_le_norm _ x).trans (hN _ (by omega) t)

theorem isMarkov : IsMarkovSemigroup P := by
  have hc : ∀ t h, ‖P t h‖ ≤ ‖h‖ := fun t h => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨N, hN⟩ := hP h ε hε
    have h1 := norm_sub_norm_le (P t h) (S N t h)
    rw [norm_sub_rev] at h1
    linarith [hN N le_rfl t, (H.isStage N).contr t h]
  have h1 : ∀ t, P t 1 = 1 := fun t => (eq_of_forall_norm_le fun ε hε => by
    obtain ⟨N, hN⟩ := hP 1 ε hε
    have := hN N le_rfl t
    rwa [(H.isStage N).unital] at this).symm
  refine { zero := ?_, add := fun s t => ?_, norm_le := fun t => ?_, continuous := fun h => ?_, positive := fun t f hf x => ?_, unital := h1 }
  · ext1 h
    refine (eq_of_forall_norm_le fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hP h (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := H.tendsto_init h (show 0 < ε / 2 by positivity)
    have e1 := hN (N + M) (by omega) 0
    have e2 := hM (N + M) (by omega)
    rw [norm_sub_rev] at e1
    change ‖P 0 h - h‖ ≤ ε
    have e3 := norm_sub_le_norm_sub_add_norm_sub (P 0 h) (S (N + M) 0 h) h
    linarith
  · ext1 h
    refine (eq_of_forall_norm_le fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hP h (ε / 3) (by positivity)
    obtain ⟨M, hM⟩ := hP (P t h) (ε / 3) (by positivity)
    have e1 := hN (N + M) (by omega) (s + t)
    have e2 := hM (N + M) (by omega) s
    have e3 := ((H.isStage (N + M)).contr s (S (N + M) t h - P t h)).trans (hN (N + M) (by omega) t)
    rw [← (H.isStage (N + M)).semi, norm_sub_rev] at e1
    rw [map_sub] at e3
    have e4 : P (s + t) h - (P s).comp (P t) h = (P (s + t) h - S (N + M) s (S (N + M) t h)) +
        (S (N + M) s (S (N + M) t h) - S (N + M) s (P t h)) + (S (N + M) s (P t h) - P s (P t h)) := by
      rw [ContinuousLinearMap.comp_apply]; abel
    rw [e4]
    have e5 := norm_add₃_le (a := P (s + t) h - S (N + M) s (S (N + M) t h))
      (b := S (N + M) s (S (N + M) t h) - S (N + M) s (P t h)) (c := S (N + M) s (P t h) - P s (P t h))
    linarith
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by rw [one_mul]; exact hc t h
  · have hu : TendstoUniformly (fun k t => S k t h) (fun t => P t h) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hP h (ε / 2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with k hk t
      rw [dist_comm, dist_eq_norm]; exact (hN k hk t).trans_lt (half_lt_self hε)
    exact hu.continuous (Frequently.of_forall fun k => (H.isStage k).cont h)
  · exact nonneg_of_contraction ((delta 𝕜 x).comp (P t)) (by change P t 1 x = 1; rw [h1]; rfl)
      (fun g => ((P t g).norm_coe_le_norm x).trans (hc t g)) hf

/-- The value at a midpoint. -/
lemma limit_y (m : ℕ) (t : ℝ≥0) (h : C(I, 𝕜)) :
    P t h (y (m + 1)) = vv (S m) (y (m + 1)) o (2 ^ (m + 1)) t h := by
  rw [H.limit_eqOn hP (m + 1) t h (by rw [stage_succ]; exact mem_insert _ _), step_y (H.gap m) (H.mid m) (H.isStep m)]

end Tower

lemma vv_eq_paper {S : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (y o : I) (lam : ℝ) (t : ℝ≥0) (h : C(I, 𝕜)) {u : ℝ≥0 → 𝕜}
    (hu : ∀ s, S s h y = u s) : vv S y o lam t h = (Real.exp (-(1 + lam) * t) : 𝕜) * h y +
      ∫ s in (0 : ℝ)..t, (Real.exp (-(1 + lam) * s) : 𝕜) * ((lam : 𝕜) * u (t - s.toNNReal) + h o) := by
  rw [vv, mul_add, ← neg_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun s : ℝ => (Real.exp (-(1 + lam) * t) : 𝕜) *
    ((Real.exp ((1 + lam) * s) : 𝕜) * ((lam : 𝕜) * S s.toNNReal h y + h o))) t
  rw [sub_self, sub_zero] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  beta_reduce
  rw [← mul_assoc, ← RCLike.ofReal_mul, ← Real.exp_add, hu]
  congr 4
  · ring
  · rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sub_nonneg.2 hs.2), NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 hs.2),
      Real.coe_toNNReal _ hs.1]

variable (𝕜) in
theorem lemma12 : Lemma12 𝕜 := by
  intro A hA ι y l r hB o ho
  obtain rfl : A = treeOp 𝕜 := hA.eq
  obtain ⟨S, H, hS0⟩ := exists_tower (𝕜 := 𝕜) hB isMarkovSemigroup_treeOp fun t g => treeOp_empty t g ho
  obtain ⟨P, hP⟩ := H.exists_limit
  refine ⟨P, H.isMarkov hP, fun h => ⟨fun t u => ?_, fun k hk t => ?_⟩⟩
  · change P t h (ι u) = _
    rw [H.limit_eqOn hP 0 t h (by rw [stage_zero]; exact ⟨u, rfl⟩), hS0, baseOp_apply]
    exact hB.emb.extOp_emb _ u
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change P t h (y (m + 1)) = _
    rw [H.limit_y hP, vv_eq_paper (u := fun s => (P s h (l (m + 1)) + P s h (r (m + 1))) / 2) _ _ _ _ _ fun s => by
      rw [((H.isStage m).aff _ _ (H.gap m) s h).mid (H.gap m).2.2.1 (H.mid m), H.limit_eqOn hP m s h (H.gap m).1,
        H.limit_eqOn hP m s h (H.gap m).2.1]]
    push_cast; rfl

end C01
