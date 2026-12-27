import C01.Code
set_option linter.all false

/-! # Convergence of trees of a fixed shape, and compactness

`Conv l u f` says that the trees `f q` eventually have the shape and the signs of `u`, and that their
labels converge to those of `u` along the filter `l`. -/

open Filter Topology Set

noncomputable section

namespace C01

instance : WeaklyLocallyCompactSpace Word where
  exists_compact_mem_nhds := by
    rintro ⟨s, f⟩
    refine ⟨range (Sigma.mk s), isCompact_range continuous_sigmaMk, ?_⟩
    exact isOpen_range_sigmaMk.mem_nhds ⟨f, rfl⟩

instance : T2Space Letter := inferInstance

namespace Tree

variable {ι : Type*}

def Conv (l : Filter ι) : Tree → (ι → Tree) → Prop
  | empty, f => ∀ᶠ q in l, f q = empty
  | leaf s i, f => ∀ᶠ q in l, f q = leaf s i
  | node p n c, f => ∃ (p' : ι → ℕ∞) (c' : ι → Fin n → Tree), (∀ᶠ q in l, f q = node (p' q) n (c' q)) ∧
      Tendsto p' l (𝓝 p) ∧ ∀ j, Conv l (c j) fun q => c' q j

lemma Conv.congr {l : Filter ι} {u : Tree} {f g : ι → Tree} (h : Conv l u f) (hfg : f =ᶠ[l] g) :
    Conv l u g := by
  cases u with
  | empty => filter_upwards [h, hfg] with q h1 h2; rw [← h2, h1]
  | leaf s i => filter_upwards [h, hfg] with q h1 h2; rw [← h2, h1]
  | node p n c =>
    obtain ⟨p', c', h1, h2⟩ := h
    refine ⟨p', c', ?_, h2⟩
    filter_upwards [h1, hfg] with q h1 h2; rw [← h2, h1]

lemma Conv.support {l : Filter ι} {u : Tree} : ∀ {f : ι → Tree}, Conv l u f →
    ∀ᶠ q in l, (f q).support = u.support := by
  induction u with
  | empty => intro f h; filter_upwards [h] with q h; rw [h]
  | leaf s i => intro f h; filter_upwards [h] with q h; rw [h]
  | node p n c ih =>
    rintro f ⟨p', c', h1, h2, h3⟩
    filter_upwards [h1, eventually_all.2 fun j => ih j (h3 j)] with q h4 h5
    rw [h4, support_node, support_node]; simp [h5]

lemma Conv.size {l : Filter ι} {u : Tree} : ∀ {f : ι → Tree}, Conv l u f →
    ∀ᶠ q in l, (f q).size = u.size := by
  induction u with
  | empty => intro f h; filter_upwards [h] with q h; rw [h]
  | leaf s i => intro f h; filter_upwards [h] with q h; rw [h]
  | node p n c ih =>
    rintro f ⟨p', c', h1, h2, h3⟩
    filter_upwards [h1, eventually_all.2 fun j => ih j (h3 j)] with q h4 h5
    rw [h4]; simp [Tree.size, h5]

/-- Trees of bounded size with leaves in a finite set converge along every ultrafilter. -/
theorem exists_conv (𝒰 : Ultrafilter ι) (S : Finset ℕ+) (N : ℕ) : ∀ f : ι → Tree,
    (∀ᶠ q in 𝒰, (f q).size ≤ N ∧ (f q).support ⊆ S) → ∃ u, Conv (𝒰 : Filter ι) u f := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f hf
  have h1 : (∀ᶠ q in 𝒰, f q = empty) ∨ (∀ᶠ q in 𝒰, ∃ x ∈ (univ : Set Bool) ×ˢ (S : Set ℕ+), f q = leaf x.1 x.2) ∨
      (∀ᶠ q in 𝒰, ∃ n ∈ Iic N, ∃ p c, f q = node p n c) := by
    rw [← Ultrafilter.eventually_or, ← Ultrafilter.eventually_or]
    filter_upwards [hf] with q hq
    rcases hfq : f q with _ | ⟨s, i⟩ | ⟨p, n, c⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨(s, i), ⟨mem_univ _, hq.2 (by rw [hfq]; rfl)⟩, rfl⟩)
    · refine Or.inr (Or.inr ⟨n, ?_, p, c, rfl⟩)
      have := hq.1; rw [hfq, Tree.size] at this; exact mem_Iic.2 (by omega)
  rcases h1 with h1 | h1 | h1
  · exact ⟨empty, h1⟩
  · obtain ⟨x, _, hx⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_univ.prod S.finite_toSet)).1 h1
    exact ⟨leaf x.1 x.2, hx⟩
  · obtain ⟨n, hn, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic N)).1 h1
    have h2 : ∀ q, ∃ (p : ℕ∞) (c : Fin n → Tree), (∃ p c, f q = node p n c) → f q = node p n c := by
      intro q
      by_cases h : ∃ p c, f q = node p n c
      · obtain ⟨p, c, h⟩ := h; exact ⟨p, c, fun _ => h⟩
      · exact ⟨0, fun _ => empty, fun h' => absurd h' h⟩
    choose p' c' hpc using h2
    have h3 : ∀ᶠ q in 𝒰, f q = node (p' q) n (c' q) := hx.mono fun q hq => hpc q hq
    obtain ⟨p, _, hp⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map p') (by simp)
    have h4 : ∀ j, ∃ u, Conv (𝒰 : Filter ι) u fun q => c' q j := by
      intro j
      have hn0 : 0 < n := j.pos
      have hN : n ≤ N := hn
      refine ih (N - 1) (by omega) _ ?_
      filter_upwards [hf, h3] with q h5 h6
      rw [h6, Tree.size, support_node] at h5
      have h7 : (c' q j).size ≤ ∑ j, (c' q j).size :=
        Finset.single_le_sum (f := fun j => (c' q j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact ⟨by omega, (subset_iUnion (fun j => (c' q j).support) j).trans h5.2⟩
    choose c hc using h4
    exact ⟨node p n c, p', c', h3, hp, hc⟩

/-- The rules are closed under convergence. -/
lemma Conv.admissible {l : Filter ι} [NeBot l] {u : Tree} : ∀ {f : ι → Tree}, Conv l u f →
    (∀ᶠ q in l, (f q).Admissible) → u.Admissible := by
  induction u with
  | empty => intro f _ _; trivial
  | leaf s i => intro f _ _; trivial
  | node p n c ih =>
    rintro f ⟨p', c', h1, h2, h3⟩ hf
    have h4 : ∀ᶠ q in l, (node (p' q) n (c' q)).Admissible := by
      filter_upwards [h1, hf] with q h5 h6; rwa [← h5]
    have h5 : ∀ᶠ q in l, ∀ j, (c' q j).support = (c j).support :=
      eventually_all.2 fun j => (h3 j).support
    obtain ⟨q0, hq0, hq0'⟩ := (h4.and h5).exists
    refine ⟨ge_of_tendsto h2 (h4.mono fun q hq => hq.1), hq0.2.1,
      fun j => ih j (h3 j) (h4.mono fun q hq => hq.2.2.1 j), fun j k hjk => ?_, fun k r m d hk => ?_⟩
    · rw [← hq0', ← hq0']; exact hq0.2.2.2.1 j k hjk
    · have h6 := h3 k
      rw [hk] at h6
      obtain ⟨r', d', h7, h8, _⟩ := h6
      refine ⟨le_of_tendsto_of_tendsto (h2.add_const 1) h8 ?_, fun j hj i hi => ?_⟩
      · filter_upwards [h4, h7] with q h9 h10
        exact (h9.2.2.2.2 k _ _ _ h10).1
      · rw [← ENat.add_one_le_iff (ENat.coe_ne_top _)]
        refine ge_of_tendsto h8 ?_
        filter_upwards [h4, h7, h5] with q h9 h10 h11
        exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).2
          ((h9.2.2.2.2 k _ _ _ h10).2 j hj i (by rw [h11]; exact hi))

lemma continuousAt_cons (n j : ℕ) (p : ℕ∞) (w : Word) :
    ContinuousAt (fun x : ℕ∞ × Letter => OnePoint.map (Word.cons n j x.1) x.2) (p, (w : Letter)) := by
  obtain ⟨s, g⟩ := w
  have h1 : 𝓝 (p, ((⟨s, g⟩ : Word) : Letter)) =
      map (fun x : ℕ∞ × (Fin s.2.length → ℕ∞) => (x.1, ((⟨s, x.2⟩ : Word) : Letter))) (𝓝 (p, g)) := by
    rw [nhds_prod_eq, OnePoint.nhds_coe_eq, Sigma.nhds_mk, Filter.map_map, nhds_prod_eq]
    have := Filter.prod_map_map_eq' (id : ℕ∞ → ℕ∞)
      ((OnePoint.some : Word → Letter) ∘ Sigma.mk s) (𝓝 p) (𝓝 g)
    rw [Filter.map_id] at this
    exact this
  rw [ContinuousAt, h1, tendsto_map'_iff]
  have h2 : Continuous fun x : ℕ∞ × (Fin s.2.length → ℕ∞) =>
      ((⟨(s.1, (n, j) :: s.2), (Fin.cons x.1 x.2 : Fin (s.2.length + 1) → ℕ∞)⟩ : Word) : Letter) := by
    refine OnePoint.continuous_coe.comp (continuous_sigmaMk.comp ?_)
    exact Continuous.finCons (A := fun _ => ℕ∞) continuous_fst continuous_snd
  exact h2.tendsto (p, g)

/-- The code is continuous. -/
lemma Conv.code {l : Filter ι} [NeBot l] {u : Tree} : ∀ {f : ι → Tree}, Conv l u f →
    (∀ᶠ q in l, (f q).Admissible) → ∀ i, Tendsto (fun q => (f q).code i) l (𝓝 (u.code i)) := by
  induction u with
  | empty => intro f h _ i; exact tendsto_const_nhds.congr' (h.mono fun q hq => by simp only [hq])
  | leaf s k => intro f h _ i; exact tendsto_const_nhds.congr' (h.mono fun q hq => by simp only [hq])
  | node p n c ih =>
    rintro f hc hf i
    have hu := hc.admissible hf
    have hs := hc.support
    obtain ⟨p', c', h1, h2, h3⟩ := hc
    have h4 : ∀ᶠ q in l, (node (p' q) n (c' q)).Admissible := by
      filter_upwards [h1, hf] with q h5 h6; rwa [← h5]
    by_cases hi : i ∈ (node p n c).support
    · obtain ⟨j, w, hj, hw, h5⟩ := code_node_word hu hi
      have h6 := ih j (h3 j) (h4.mono fun q hq => hq.2.2.1 j) i
      rw [hw] at h6
      have h7 := (continuousAt_cons n j p w).tendsto.comp (h2.prodMk_nhds h6)
      rw [h5]
      refine h7.congr' ?_
      filter_upwards [h1, h4, (h3 j).support] with q h8 h9 h10
      rw [h8, code_node h9 (by rw [h10]; exact hj)]; rfl
    · rw [(code_eq_infty _ _).2 hi]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs] with q hq
      rw [(code_eq_infty _ _).2 (by rwa [hq])]

/-! ### Continuity of the generator and of the semigroup along `Conv` -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma Conv.keep {l : Filter ι} {p : ℕ∞} {n m : ℕ} {c : Fin n → Tree} {p' : ι → ℕ∞}
    {c' : ι → Fin n → Tree} (h2 : Tendsto p' l (𝓝 p)) (h3 : ∀ j, Conv l (c j) fun q => c' q j)
    (e : Fin m ↪o Fin n) : Conv l (keep p c e) fun q => Tree.keep (p' q) (c' q) e := by
  rcases eq_or_ne m 1 with rfl | hm1
  · simp_rw [keep_one]; exact h3 _
  · simp_rw [keep_ne hm1]
    exact ⟨p', fun q => c' q ∘ e, Eventually.of_forall fun q => rfl, h2, fun j => h3 _⟩

lemma Conv.update {l : Filter ι} {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} {p' : ι → ℕ∞}
    {c' : ι → Fin n → Tree} (h2 : Tendsto p' l (𝓝 p)) (h3 : ∀ j, Conv l (c j) fun q => c' q j)
    (j : Fin n) {v : Tree} {g : ι → Tree} (hg : Conv l v g) :
    Conv l (node p n (Function.update c j v)) fun q => node (p' q) n (Function.update (c' q) j (g q)) := by
  refine ⟨p', fun q => Function.update (c' q) j (g q), Eventually.of_forall fun q => rfl, h2, fun k => ?_⟩
  rcases eq_or_ne k j with rfl | hk
  · simpa using hg
  · simpa [Function.update_of_ne hk] using h3 k

lemma genL_tendsto {l : Filter ι} [NeBot l] {u : Tree} : ∀ {f : ι → Tree}, Conv l u f →
    (∀ᶠ q in l, (f q).Admissible) → ∀ {lq : ι → ℝ} {l0 : ℝ}, Tendsto lq l (𝓝 l0) →
    ∀ {hq : ι → Tree → V} {h : Tree → V},
    (∀ v g, Conv l v g → (∀ᶠ q in l, (g q).Admissible ∧ Sub (g q) (f q)) →
      Tendsto (fun q => hq q (g q)) l (𝓝 (h v))) →
    Tendsto (fun q => genL (lq q) (hq q) (f q)) l (𝓝 (genL l0 h u)) := by
  induction u with
  | empty =>
    intro f hc hf lq l0 hl hq h H
    refine tendsto_const_nhds.congr' (hc.mono fun q hq => ?_)
    simp only [hq, genL_empty]
  | leaf s i =>
    intro f hc hf lq l0 hl hq h H
    have h1 := H empty (fun _ => empty) (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun q => ⟨trivial, sub_empty _⟩)
    have h2 := H (leaf s i) f hc (hf.mono fun q hq => ⟨hq, Sub.refl _⟩)
    rw [genL_leaf]
    refine ((tendsto_const_nhds.sub hl).smul (h1.sub h2)).congr' (hc.mono fun q hq => ?_)
    simp only [hq, genL_leaf]
  | node p n c ih =>
    intro f hc hf lq l0 hl hq h H
    have hu := hc.admissible hf
    have h0 := H _ f hc (hf.mono fun q hq => ⟨hq, Sub.refl _⟩)
    obtain ⟨p', c', h1, h2, h3⟩ := hc
    have h4 : ∀ᶠ q in l, (node (p' q) n (c' q)).Admissible := by
      filter_upwards [h1, hf] with q h5 h6; rwa [← h5]
    have hn := hu.2.1
    rw [genL_node]
    have h5 : ∀ e : Fin (n / 2) ↪o Fin n, Tendsto (fun q => hq q (Tree.keep (p' q) (c' q) e) - hq q (f q)) l
        (𝓝 (h (Tree.keep p c e) - h (node p n c))) := fun e => by
      refine (H _ _ (Conv.keep h2 h3 e) ?_).sub h0
      filter_upwards [h1, h4] with q h6 h7
      rw [h6]; exact admissible_keep h7 (by omega) e
    have h6 : ∀ j, Tendsto (fun q => genL (lq q + loss (p' q) n)
        (fun v => hq q (node (p' q) n (Function.update (c' q) j v))) (c' q j)) l
        (𝓝 (genL (l0 + loss p n) (fun v => h (node p n (Function.update c j v))) (c j))) := fun j => by
      refine ih j (h3 j) (h4.mono fun q hq => hq.2.2.1 j)
        (hl.add (((continuous_loss hn).tendsto p).comp h2)) fun v g hg hg' => ?_
      refine H _ _ (Conv.update h2 h3 j hg) ?_
      filter_upwards [h1, h4, hg'] with q h6 h7 h8
      rw [h6]
      exact ⟨h7.map (admissible_update h7.2.2.1 h8.1) (sub_update h8.2), sub_node (sub_update h8.2)⟩
    refine ((tendsto_const_nhds.smul (tendsto_finset_sum _ fun e _ => h5 e)).add
      (tendsto_finset_sum _ fun j _ => h6 j)).congr' ?_
    filter_upwards [h1] with q h7
    rw [h7, genL_node]

/-- Continuity along `Conv l`. -/
def TC (l : Filter ι) (h : Tree → V) : Prop :=
  ∀ v g, Conv l v g → (∀ᶠ q in l, (g q).Admissible) → Tendsto (fun q => h (g q)) l (𝓝 (h v))

lemma TC.iterate {l : Filter ι} [NeBot l] {h : Tree → V} (H : TC l h) (k : ℕ) :
    TC l (generator^[k] h) := by
  induction k with
  | zero => exact H
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun v g hg hg' => genL_tendsto hg hg' (lq := fun _ => 0) tendsto_const_nhds
      (hq := fun _ => generator^[k] h) fun v g h1 h2 => ih v g h1 (h2.mono fun q hq => hq.1)

theorem expectation_tendsto [CompleteSpace V] {l : Filter ι} [NeBot l] {h : Tree → V} (H : TC l h) {M : ℝ}
    (hM : ∀ u : Tree, u.Admissible → ‖h u‖ ≤ M) {t : ℝ} {tq : ι → ℝ} (ht : Tendsto tq l (𝓝 t))
    {u : Tree} {f : ι → Tree} (hc : Conv l u f) (hf : ∀ᶠ q in l, (f q).Admissible) :
    Tendsto (fun q => expectation (tq q) h (f q)) l (𝓝 (expectation t h u)) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => (((|t| + 1) * (2 * u.size)) ^ k / (k.factorial : ℝ)) * M)
    ((Real.summable_pow_div_factorial _).mul_right M)
    (fun k => ((ht.pow k).div_const _).smul (H.iterate k u f hc hf)) ?_
  have ht' : ∀ᶠ q in l, |tq q| ≤ |t| + 1 :=
    (ht.abs.eventually (gt_mem_nhds (lt_add_one |t|))).mono fun q hq => hq.le
  filter_upwards [hf, hc.size, ht'] with q h1 h2 h4 k
  have h3 := Chain.gen_iter_bound good (h := h) (N := u.size) (M := M) (fun x hx _ => hM x hx) k (f q) h1 h2.le
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, mul_pow]
  calc |tq q| ^ k / k.factorial * ‖(generator^[k] h) (f q)‖
      ≤ (|t| + 1) ^ k / k.factorial * ((2 * u.size) ^ k * M) :=
        mul_le_mul (by gcongr) h3 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### Size of a normal tree in terms of its words -/

def WordLe (A d : ℕ) (w : Word) : Prop := w.1.2.length ≤ d ∧ ∀ x ∈ w.1.2, x.1 ≤ A

def sizeBound (A : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => A + A * sizeBound A d + 1

lemma size_normal_le (A : ℕ) (u : Tree) : ∀ d, u.Admissible →
    (∀ i w, u.code i = (w : Word) → WordLe A d w) → u.normal.size ≤ sizeBound A d := by
  induction u with
  | empty => intro d _ _; simp [normal, Tree.size]
  | leaf s i => intro d _ _; cases d <;> simp [normal, Tree.size, sizeBound]
  | node p n c ih =>
    intro d h hw
    by_cases hu : (node p n c).support = ∅
    · rw [normal_eq_empty hu]; simp [Tree.size]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hu
      obtain ⟨j, w, hj, h1, h2⟩ := code_node_word h hi
      have h3 := hw i _ h2
      have h3' : w.1.2.length + 1 ≤ d := h3.1
      have h4 : n ≤ A := h3.2 (n, j) (by simp [Word.cons])
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have h5 : ∀ k, (c k).normal.size ≤ sizeBound A d := fun k => by
        refine ih k d (h.2.2.1 k) fun i w hiw => ?_
        have hik : i ∈ (c k).support := (code_ne_infty _ _).1 (by rw [hiw]; exact OnePoint.coe_ne_infty _)
        have h6 := hw i (Word.cons n k p w) (by rw [code_node h hik, hiw]; rfl)
        exact ⟨Nat.le_of_succ_le_succ h6.1, fun x hx => h6.2 x (List.mem_cons_of_mem _ hx)⟩
      rw [normal, if_neg hu, Tree.size, sizeBound]
      have h6 : ∑ k, (c k).normal.size ≤ n * sizeBound A d := by
        simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => h5 k
      have h7 := Nat.mul_le_mul_right (sizeBound A d) h4
      omega

/-- If the words of admissible trees converge to present words on a finite list, then the normal trees
converge along every ultrafilter. -/
theorem exists_conv_of_code (𝒰 : Ultrafilter ι) (J : Finset ℕ+) {f : ι → Tree} {x : ℕ+ → Letter}
    (hx : ∀ i ∈ J, x i ≠ OnePoint.infty) (hf : ∀ᶠ q in 𝒰, (f q).Admissible ∧ (f q).support ⊆ J)
    (hlim : ∀ i ∈ J, Tendsto (fun q => (f q).code i) 𝒰 (𝓝 (x i))) :
    ∃ w : Tree, w.Admissible ∧ w.support ⊆ J ∧ Conv (𝒰 : Filter ι) w (fun q => (f q).normal) ∧
      ∀ i ∈ J, w.code i = x i := by
  have h1 : ∀ i ∈ J, ∃ w : Word, x i = w := fun i hi => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hx i hi); exact ⟨w, hw.symm⟩
  have h2 : ∀ i : J, ∃ w : Word, x i = w := fun i => h1 i i.2
  choose W hW using h2
  obtain ⟨d, hd⟩ : ∃ d, ∀ i : J, (W i).1.2.length ≤ d :=
    ⟨Finset.univ.sup fun i => (W i).1.2.length, fun i => Finset.le_sup (f := fun i => (W i).1.2.length) (Finset.mem_univ i)⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ i : J, ∀ y ∈ (W i).1.2, y.1 ≤ A := by
    refine ⟨Finset.univ.sup fun i => ((W i).1.2.map Prod.fst).sum, fun i y hy => ?_⟩
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)).trans
      (Finset.le_sup (f := fun i => ((W i).1.2.map Prod.fst).sum) (Finset.mem_univ i))
  have h3 : ∀ᶠ q in 𝒰, ∀ i : J, ∃ g, (f q).code i = ((⟨(W i).1, g⟩ : Word) : Letter) := by
    refine eventually_all.2 fun i => ?_
    have h4 := hlim i i.2
    rw [hW i, OnePoint.nhds_coe_eq] at h4
    rw [show W i = ⟨(W i).1, (W i).2⟩ from rfl, Sigma.nhds_mk, Filter.map_map] at h4
    have h5 : range ((fun w : Word => (w : Letter)) ∘ Sigma.mk (W i).1) ∈
      map ((fun w : Word => (w : Letter)) ∘ Sigma.mk (W i).1) (𝓝 (W i).2) := range_mem_map
    filter_upwards [h4 h5] with q hq
    obtain ⟨g, hg⟩ := hq
    exact ⟨g, hg.symm⟩
  have h4 : ∀ᶠ q in 𝒰, (f q).normal.size ≤ sizeBound A d ∧ (f q).normal.support ⊆ J := by
    filter_upwards [hf, h3] with q h5 h6
    refine ⟨size_normal_le A _ d h5.1 fun i w hiw => ?_, by rw [support_normal]; exact h5.2⟩
    have hiJ : i ∈ J := h5.2 ((code_ne_infty _ _).1 (by rw [hiw]; exact OnePoint.coe_ne_infty _))
    obtain ⟨g, hg⟩ := h6 ⟨i, hiJ⟩
    rw [hiw] at hg
    have := OnePoint.coe_injective hg
    subst this
    exact ⟨hd ⟨i, hiJ⟩, hA ⟨i, hiJ⟩⟩
  obtain ⟨w, hw⟩ := exists_conv 𝒰 J _ _ h4
  have h5 : ∀ᶠ q in 𝒰, (f q).normal.Admissible := hf.mono fun q hq => hq.1.normal.1
  refine ⟨w, hw.admissible h5, ?_, hw, fun i hi => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := (hw.support.and h4).exists
    rw [← hq]; exact hq'.2
  · refine tendsto_nhds_unique (hw.code h5 i) ((hlim i hi).congr' ?_)
    exact hf.mono fun q hq => by simp only [code_normal hq.1]

end Tree

end C01
