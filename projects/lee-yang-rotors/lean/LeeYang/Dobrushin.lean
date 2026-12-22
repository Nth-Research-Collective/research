import LeeYang.Moments

/-! Dobrushin's comparison argument for a positive weight on `(S^{D-1})^V`. -/

open Finset Filter Topology MeasureTheory Function

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem measurePreserving_resample (v : V) :
    MeasurePreserving (fun p : (V → Sph m) × Sph m => update p.1 v p.2)
      ((Measure.pi fun _ => sigma m).prod (sigma m)) (Measure.pi fun _ => sigma m) := by
  have hmeas : Measurable fun p : (V → Sph m) × Sph m => update p.1 v p.2 := by
    have : Continuous fun p : (V → Sph m) × Sph m => update p.1 v p.2 :=
      Continuous.update continuous_fst v continuous_snd
    exact this.measurable
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : (V → Sph m) × Sph m => update p.1 v p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (update s v Set.univ)) ×ˢ s v := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h v⟩
      by_cases hi : i = v
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h2, h3⟩ i
      by_cases hi : i = v
      · subst hi; simpa using h3
      · simpa [hi] using h2 i
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase univ _ (mem_univ v),
    ← mul_prod_erase univ (fun i => sigma m (s i)) (mem_univ v)]
  have h2 : ∏ i ∈ univ.erase v, sigma m (update s v Set.univ i) = ∏ i ∈ univ.erase v, sigma m (s i) :=
    prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  rw [h2]; simp [mul_comm]

@[fun_prop]
theorem continuous_upd (v : V) : Continuous fun p : (V → Sph m) × Sph m => update p.1 v p.2 :=
  Continuous.update continuous_fst v continuous_snd

theorem continuous_upd1 (v : V) (a : Sph m) : Continuous fun s : V → Sph m => update s v a :=
  Continuous.update continuous_id v continuous_const

theorem continuous_upd2 (v : V) (s : V → Sph m) : Continuous fun a : Sph m => update s v a :=
  Continuous.update continuous_const v continuous_id

theorem resample (v : V) {G : (V → Sph m) → ℝ} (hG : Continuous G) :
    ∫ s, G s ∂(Measure.pi fun _ => sigma m) =
      ∫ s, ∫ t, G (update s v t) ∂(sigma m) ∂(Measure.pi fun _ => sigma m) := by
  have h := measurePreserving_resample (m := m) v
  conv_lhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hG.aestronglyMeasurable]
  have hc : Continuous fun p : (V → Sph m) × Sph m => G (update p.1 v p.2) := hG.comp (continuous_upd v)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact integral_prod _ (Integrable.of_bound hc.aestronglyMeasurable K (Eventually.of_forall fun p => hK p trivial))

theorem resample' (v : V) {G : (V → Sph m) → ℝ} (hG : Continuous G) :
    ∫ s, G s ∂(Measure.pi fun _ => sigma m) =
      ∫ t, ∫ s, G (update s v t) ∂(Measure.pi fun _ => sigma m) ∂(sigma m) := by
  rw [resample v hG]
  have hc : Continuous fun p : (V → Sph m) × Sph m => G (update p.1 v p.2) := hG.comp (continuous_upd v)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact integral_integral_swap (Integrable.of_bound hc.aestronglyMeasurable K
    (Eventually.of_forall fun p => hK p trivial))

/-- A positive continuous weight. -/
structure Wt (m : ℕ) (V : Type u) where
  w : (V → Sph m) → ℝ
  cont : Continuous w
  pos : ∀ s, 0 < w s

variable (W : Wt m V)

/-- Conditional expectation given all spins except the one at `v`. -/
noncomputable def Wt.P (v : V) (F : (V → Sph m) → ℝ) (s : V → Sph m) : ℝ :=
  (∫ t, F (update s v t) * W.w (update s v t) ∂(sigma m)) / ∫ t, W.w (update s v t) ∂(sigma m)

/-- Conditional expectation given that the spin at `y` is `a`. -/
noncomputable def Wt.E (y : V) (a : Sph m) (F : (V → Sph m) → ℝ) : ℝ :=
  (∫ s, F (update s y a) * W.w (update s y a) ∂(Measure.pi fun _ => sigma m)) /
    ∫ s, W.w (update s y a) ∂(Measure.pi fun _ => sigma m)

theorem int_pos_sph {f : Sph m → ℝ} (hf : Continuous f) (h : ∀ t, 0 < f t) : 0 < ∫ t, f t ∂(sigma m) := by
  obtain ⟨t₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨e1S m, trivial⟩ hf.continuousOn
  have h1 := integral_mono (integrable_const (f t₀)) (sph_int hf) fun t => hmin (Set.mem_univ t)
  have : f t₀ ≤ ∫ t, f t ∂(sigma m) := by simpa using h1
  exact (h t₀).trans_le this

theorem int_pos_pi {f : (V → Sph m) → ℝ} (hf : Continuous f) (h : ∀ t, 0 < f t) :
    0 < ∫ t, f t ∂(Measure.pi fun _ => sigma m) :=
  integral_pos_spins f hf (fun s => (h s).le) (fun _ => e1S m) (h _).ne'

theorem Wt.N_pos (v : V) (s : V → Sph m) : 0 < ∫ t, W.w (update s v t) ∂(sigma m) :=
  int_pos_sph (W.cont.comp (continuous_upd2 v s)) fun _ => W.pos _

theorem Wt.Z_pos (y : V) (a : Sph m) : 0 < ∫ s, W.w (update s y a) ∂(Measure.pi fun _ => sigma m) :=
  int_pos_pi (W.cont.comp (continuous_upd1 y a)) fun _ => W.pos _

theorem cont_int_upd (v : V) {G : (V → Sph m) → ℝ} (hG : Continuous G) :
    Continuous fun s => ∫ t, G (update s v t) ∂(sigma m) := by
  have hc : Continuous fun p : (V → Sph m) × Sph m => G (update p.1 v p.2) := hG.comp (continuous_upd v)
  have := continuous_parametric_integral_of_continuous (μ := sigma m)
    (f := fun s t => G (update s v t)) hc isCompact_univ
  simpa using this

theorem Wt.P_cont (v : V) {F : (V → Sph m) → ℝ} (hF : Continuous F) : Continuous (W.P v F) :=
  (cont_int_upd v (G := fun s => F s * W.w s) (hF.mul W.cont)).div (cont_int_upd v W.cont)
    fun s => (W.N_pos v s).ne'

theorem Wt.E_P {v y : V} (hvy : v ≠ y) (a : Sph m) {F : (V → Sph m) → ℝ} (hF : Continuous F) :
    W.E y a (W.P v F) = W.E y a F := by
  unfold Wt.E
  congr 1
  have c1 : Continuous fun s : V → Sph m => W.P v F (update s y a) * W.w (update s y a) :=
    ((W.P_cont v hF).comp (continuous_upd1 y a)).mul (W.cont.comp (continuous_upd1 y a))
  have c2 : Continuous fun s : V → Sph m => F (update s y a) * W.w (update s y a) :=
    (hF.comp (continuous_upd1 y a)).mul (W.cont.comp (continuous_upd1 y a))
  rw [resample v c1, resample v c2]
  congr 1; funext s
  have h1 : ∀ t, update (update s v t) y a = update (update s y a) v t := fun t => update_comm hvy.symm _ _ _ |>.symm
  have h2 : ∀ t, W.P v F (update (update s y a) v t) = W.P v F (update s y a) := by
    intro t; unfold Wt.P; simp only [update_idem]
  simp only [h1, h2]
  rw [integral_const_mul]
  unfold Wt.P
  exact div_mul_cancel₀ _ (W.N_pos v _).ne'

/-- `F` changes by at most `δ v` when only the spin at `v` changes. -/
def Osc (F : (V → Sph m) → ℝ) (δ : V → ℝ) : Prop := ∀ v s t, |F (update s v t) - F s| ≤ δ v

theorem Osc.nonneg {F : (V → Sph m) → ℝ} {δ : V → ℝ} (h : Osc F δ) (v : V) : 0 ≤ δ v :=
  (abs_nonneg _).trans (h v (fun _ => e1S m) (e1S m))

theorem Osc.total {F : (V → Sph m) → ℝ} {δ : V → ℝ} (h : Osc F δ) (s s' : V → Sph m) :
    |F s - F s'| ≤ ∑ v, δ v := by
  have key : ∀ T : Finset V, |F (fun v => if v ∈ T then s v else s' v) - F s'| ≤ ∑ v ∈ T, δ v := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert v T hv ih =>
      have h1 : (fun w => if w ∈ insert v T then s w else s' w) =
          update (fun w => if w ∈ T then s w else s' w) v (s v) := by
        funext w
        by_cases hw : w = v
        · subst hw; simp
        · simp [hw]
      rw [h1, sum_insert hv]
      calc _ ≤ |F (update (fun w => if w ∈ T then s w else s' w) v (s v)) - F (fun w => if w ∈ T then s w else s' w)| +
          |F (fun w => if w ∈ T then s w else s' w) - F s'| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add (h v _ _) ih
  simpa using key univ

/-- Interdependence of the one-site laws. -/
def Wt.Dob (c : V → V → ℝ) : Prop := ∀ v w, v ≠ w → ∀ (s : V → Sph m) (b : Sph m) (g : Sph m → ℝ) (d : ℝ),
  Continuous g → (∀ t t', |g t - g t'| ≤ d) →
  |(∫ t, g t * W.w (update (update s w b) v t) ∂(sigma m)) / (∫ t, W.w (update (update s w b) v t) ∂(sigma m)) -
    (∫ t, g t * W.w (update s v t) ∂(sigma m)) / (∫ t, W.w (update s v t) ∂(sigma m))| ≤ c v w * d

/-- Averages with a positive weight. -/
theorem avg_diff_le {f g p : Sph m → ℝ} (hf : Continuous f) (hg : Continuous g) (hp : Continuous p)
    (hpos : ∀ t, 0 < p t) {d : ℝ} (h : ∀ t, |f t - g t| ≤ d) :
    |(∫ t, f t * p t ∂(sigma m)) / (∫ t, p t ∂(sigma m)) -
      (∫ t, g t * p t ∂(sigma m)) / (∫ t, p t ∂(sigma m))| ≤ d := by
  have hN := int_pos_sph hp hpos
  rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN,
    ← integral_sub (sph_int (by fun_prop)) (sph_int (by fun_prop)), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (sph_int (by fun_prop)) (sph_int (by fun_prop))
    fun t => ?_)
  show |f t * p t - g t * p t| ≤ d * p t
  rw [← sub_mul, abs_mul, abs_of_pos (hpos t)]
  exact mul_le_mul_of_nonneg_right (h t) (hpos t).le

theorem Wt.P_osc {c : V → V → ℝ} (hc : W.Dob c) (v : V) {F : (V → Sph m) → ℝ} (hF : Continuous F)
    {δ : V → ℝ} (hδ : Osc F δ) : Osc (W.P v F) fun w => if w = v then 0 else δ w + c v w * δ v := by
  intro w s b
  show |W.P v F (update s w b) - W.P v F s| ≤ if w = v then 0 else δ w + c v w * δ v
  split_ifs with hw
  · subst hw; unfold Wt.P; simp only [update_idem]; simp
  have hvw : v ≠ w := fun h => hw h.symm
  let g : Sph m → ℝ := fun t => F (update s v t)
  have hg : Continuous g := hF.comp (continuous_upd2 v s)
  have h1 := hc v w hvw s b g (δ v) hg (fun t t' => by
    have := hδ v (update s v t') t
    rwa [update_idem] at this)
  have h2 := avg_diff_le (f := fun t => F (update (update s w b) v t)) (g := g)
    (p := fun t => W.w (update (update s w b) v t)) (hF.comp (continuous_upd2 v _)) hg
    (W.cont.comp (continuous_upd2 v _)) (fun _ => W.pos _) (d := δ w) (fun t => by
      have := hδ w (update s v t) b
      rwa [update_comm hvw] at this)
  unfold Wt.P
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h2 h1

/-- `e` controls the influence of the spin at `y`. -/
def Wt.Est (y : V) (e : V → ℝ) : Prop := (∀ w, 0 ≤ e w) ∧ ∀ (F : (V → Sph m) → ℝ) (δ : V → ℝ),
  Continuous F → Osc F δ → ∀ a a', |W.E y a F - W.E y a' F| ≤ ∑ w, e w * δ w

theorem Wt.E_between (y : V) (a : Sph m) {F : (V → Sph m) → ℝ} (hF : Continuous F) {A B : ℝ}
    (h : ∀ s, A ≤ F s ∧ F s ≤ B) : A ≤ W.E y a F ∧ W.E y a F ≤ B := by
  have hZ := W.Z_pos y a
  have c1 : Continuous fun s : V → Sph m => W.w (update s y a) := W.cont.comp (continuous_upd1 y a)
  have c2 : Continuous fun s : V → Sph m => F (update s y a) := hF.comp (continuous_upd1 y a)
  unfold Wt.E
  constructor
  · rw [le_div_iff₀ hZ, ← integral_const_mul]
    exact integral_mono (integrable_spins_real (by fun_prop)) (integrable_spins_real (by fun_prop))
      fun s => mul_le_mul_of_nonneg_right (h _).1 (W.pos _).le
  · rw [div_le_iff₀ hZ, ← integral_const_mul]
    exact integral_mono (integrable_spins_real (by fun_prop)) (integrable_spins_real (by fun_prop))
      fun s => mul_le_mul_of_nonneg_right (h _).2 (W.pos _).le

theorem Wt.est_one (y : V) : W.Est y fun _ => 1 := by
  refine ⟨fun _ => zero_le_one, fun F δ hF hδ a a' => ?_⟩
  simp only [one_mul]
  -- all values of `F` lie in an interval of length `∑ δ`
  obtain ⟨s₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ : V => e1S m, trivial⟩ hF.continuousOn
  have h1 : ∀ s, F s₀ ≤ F s ∧ F s ≤ F s₀ + ∑ v, δ v := fun s =>
    ⟨hmin (Set.mem_univ s), by have := (abs_le.1 (hδ.total s s₀)).2; linarith⟩
  have h2 := W.E_between y a hF h1
  have h3 := W.E_between y a' hF h1
  rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem Wt.Est.step {c : V → V → ℝ} (hc : W.Dob c) (hc0 : ∀ v w, 0 ≤ c v w) {y v : V} (hvy : v ≠ y)
    {e : V → ℝ} (he : W.Est y e) : W.Est y (update e v (∑ w ∈ univ.erase v, c v w * e w)) := by
  refine ⟨fun w => ?_, fun F δ hF hδ a a' => ?_⟩
  · by_cases hw : w = v
    · subst hw; rw [update_self]; exact sum_nonneg fun w _ => mul_nonneg (hc0 _ _) (he.1 _)
    · rw [update_of_ne hw]; exact he.1 w
  · have h1 := he.2 _ _ (W.P_cont v hF) (W.P_osc hc v hF hδ) a a'
    rw [W.E_P hvy a hF, W.E_P hvy a' hF] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ (fun w => update e v _ w * δ w) (mem_univ v)]
    simp only [if_true, mul_zero, zero_add, update_self]
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [if_neg (ne_of_mem_erase hw), update_of_ne (ne_of_mem_erase hw)]; ring

/-- The influence of the spin at `y` decays exponentially. -/
theorem Wt.decay {c : V → V → ℝ} (hc : W.Dob c) (hc0 : ∀ v w, 0 ≤ c v w) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hsum : ∀ v, ∑ w, c v w ≤ α) (y : V) (l : V → ℕ) (hly : l y = 0)
    (hl : ∀ v w, c v w ≠ 0 → l v ≤ l w + 1) : W.Est y fun w => α ^ l w := by
  have hmono : ∀ {p q : ℕ}, p ≤ q → α ^ q ≤ α ^ p := fun h => pow_le_pow_of_le_one hα0 hα1 h
  have mono : ∀ {e e' : V → ℝ}, W.Est y e → (∀ w, e w ≤ e' w) → W.Est y e' := fun h1 h2 =>
    ⟨fun w => (h1.1 w).trans (h2 w), fun F δ hF hδ a a' => (h1.2 F δ hF hδ a a').trans
      (sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (h2 w) (hδ.nonneg w))⟩
  have key : ∀ k : ℕ, W.Est y fun w => α ^ min k (l w) := by
    intro k
    induction k with
    | zero => simpa using W.est_one y
    | succ k ih =>
      have h1 : ∀ T : Finset V, W.Est y fun w => if w ∈ T then α ^ min (k + 1) (l w) else α ^ min k (l w) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simpa using ih
        | insert v T hv ihT =>
          by_cases hvy : v = y
          · refine mono ihT fun w => ?_
            by_cases hw : w = v
            · subst hw; simp [hvy, hly]
            · simp [hw]
          · refine mono (ihT.step W hc hc0 hvy) fun w => ?_
            by_cases hw : w = v
            · subst hw
              rw [update_self, if_pos (mem_insert_self _ _)]
              have h2 : ∀ w' ∈ univ.erase w, c w w' * (if w' ∈ T then α ^ min (k + 1) (l w') else α ^ min k (l w')) ≤
                  c w w' * α ^ (min (k + 1) (l w) - 1) := by
                intro w' _
                by_cases h0 : c w w' = 0
                · rw [h0]; simp
                · have h3 := hl _ _ h0
                  refine mul_le_mul_of_nonneg_left ?_ (hc0 _ _)
                  split_ifs <;> exact hmono (by omega)
              refine (sum_le_sum h2).trans ?_
              rw [← sum_mul]
              have h4 : ∑ w' ∈ univ.erase w, c w w' ≤ α :=
                (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hc0 _ _).trans (hsum w)
              refine (mul_le_mul_of_nonneg_right h4 (pow_nonneg hα0 _)).trans ?_
              rw [← pow_succ']
              exact hmono (by omega)
            · rw [update_of_ne hw]; simp [hw]
      simpa using h1 univ
  refine mono (key (∑ w, l w)) fun w => le_of_eq ?_
  rw [min_eq_right (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ w))]

/-- Covariance bound. -/
theorem Wt.cov_le (y : V) {F : (V → Sph m) → ℝ} (hF : Continuous F) {G : Sph m → ℝ} (hG : Continuous G)
    (hG1 : ∀ t, |G t| ≤ 1) {B : ℝ} (hB : ∀ a a', |W.E y a F - W.E y a' F| ≤ B) :
    |(∫ s, (F s * G (s y)) * W.w s ∂(Measure.pi fun _ => sigma m)) / (∫ s, W.w s ∂(Measure.pi fun _ => sigma m)) -
      (∫ s, F s * W.w s ∂(Measure.pi fun _ => sigma m)) / (∫ s, W.w s ∂(Measure.pi fun _ => sigma m)) *
      ((∫ s, G (s y) * W.w s ∂(Measure.pi fun _ => sigma m)) / (∫ s, W.w s ∂(Measure.pi fun _ => sigma m)))| ≤ B := by
  set π := (Measure.pi fun _ : V => sigma m) with hπ
  set Z := ∫ s, W.w s ∂π with hZ
  have hZ0 : 0 < Z := int_pos_pi W.cont W.pos
  have hW := W.cont
  set μF := (∫ s, F s * W.w s ∂π) / Z with hμF
  let z : Sph m → ℝ := fun a => ∫ s, W.w (update s y a) ∂π
  have hz0 : ∀ a, 0 < z a := W.Z_pos y
  have hzc : Continuous z := by
    have hc : Continuous fun p : Sph m × (V → Sph m) => W.w (update p.2 y p.1) :=
      W.cont.comp ((continuous_upd y).comp continuous_swap)
    have := continuous_parametric_integral_of_continuous (μ := π) (f := fun a s => W.w (update s y a)) hc isCompact_univ
    simpa using this
  have hEc : Continuous fun a => W.E y a F := by
    have hc : Continuous fun p : Sph m × (V → Sph m) => F (update p.2 y p.1) * W.w (update p.2 y p.1) :=
      (hF.mul W.cont).comp ((continuous_upd y).comp continuous_swap)
    have := continuous_parametric_integral_of_continuous (μ := π)
      (f := fun a s => F (update s y a) * W.w (update s y a)) hc isCompact_univ
    have h2 : Continuous fun a => ∫ s, F (update s y a) * W.w (update s y a) ∂π := by simpa using this
    exact h2.div hzc fun a => (hz0 a).ne'
  have hZz : Z = ∫ a, z a ∂(sigma m) := resample' y W.cont
  -- disintegration
  have hdis : ∀ g : Sph m → ℝ, Continuous g → ∫ s, (F s * g (s y)) * W.w s ∂π =
      ∫ a, g a * (z a * W.E y a F) ∂(sigma m) := by
    intro g hg
    rw [hπ, resample' y (G := fun s => (F s * g (s y)) * W.w s) (by fun_prop)]
    congr 1; funext a
    have h1 : z a * W.E y a F = ∫ s, F (update s y a) * W.w (update s y a) ∂π :=
      mul_div_cancel₀ _ (hz0 a).ne'
    rw [h1, ← integral_const_mul]
    congr 1; funext s; rw [update_self]; ring
  have hdis1 : ∀ g : Sph m → ℝ, Continuous g → ∫ s, g (s y) * W.w s ∂π = ∫ a, g a * z a ∂(sigma m) := by
    intro g hg
    rw [hπ, resample' y (G := fun s => g (s y) * W.w s) (by fun_prop)]
    congr 1; funext a
    rw [← integral_const_mul]
    congr 1; funext s; rw [update_self]
  have hμ : μF * Z = ∫ a, z a * W.E y a F ∂(sigma m) := by
    rw [hμF, div_mul_cancel₀ _ hZ0.ne']
    have := hdis (fun _ => 1) continuous_const
    simpa using this
  -- the conditional means are close to the mean
  have hclose : ∀ a, |W.E y a F - μF| ≤ B := by
    intro a
    have h1 : W.E y a F - μF = (∫ a', z a' * (W.E y a F - W.E y a' F) ∂(sigma m)) / Z := by
      rw [eq_div_iff hZ0.ne', sub_mul, hμ, hZz, ← integral_const_mul, ← integral_sub]
      · congr 1; funext a'; ring
      · exact sph_int (by fun_prop)
      · exact sph_int (by fun_prop)
    rw [h1, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0, hZz, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (sph_int (by fun_prop)) (sph_int (by fun_prop))
      fun a' => ?_)
    show |z a' * (W.E y a F - W.E y a' F)| ≤ B * z a'
    rw [abs_mul, abs_of_pos (hz0 a'), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB a a') (hz0 a').le
  have h2 : (∫ s, (F s * G (s y)) * W.w s ∂π) / Z - μF * ((∫ s, G (s y) * W.w s ∂π) / Z) =
      (∫ a, G a * z a * (W.E y a F - μF) ∂(sigma m)) / Z := by
    rw [hdis G hG, hdis1 G hG, ← mul_div_assoc, ← sub_div]
    congr 1
    rw [← integral_const_mul, ← integral_sub (sph_int (by fun_prop)) (sph_int (by fun_prop))]
    congr 1; funext a; ring
  rw [h2, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0, hZz, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (sph_int (by fun_prop)) (sph_int (by fun_prop))
    fun a => ?_)
  show |G a * z a * (W.E y a F - μF)| ≤ B * z a
  rw [abs_mul, abs_mul, abs_of_pos (hz0 a)]
  have h3 : |G a| * z a ≤ z a := mul_le_of_le_one_left (hz0 a).le (hG1 a)
  calc |G a| * z a * |W.E y a F - μF| ≤ z a * B :=
        mul_le_mul h3 (hclose a) (abs_nonneg _) (hz0 a).le
    _ = _ := mul_comm _ _

end LeeYang
