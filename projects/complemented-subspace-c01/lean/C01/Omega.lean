import C01.Topo
set_option linter.all false

/-! # The compact space `Ω`: finite restrictions are trees, the coordinates `F_i` are continuous -/

open Filter Topology Set

noncomputable section

namespace C01

open Tree

lemma code_mem {u : Tree} (h : u.Admissible) : u.code ∈ Omega := subset_closure ⟨u, h, rfl⟩

/-- The point of `Ω` given by an admissible tree. -/
def pt (u : Tree) (h : u.Admissible) : Omega := ⟨u.code, code_mem h⟩

lemma Tree.finite_support (u : Tree) : u.support.Finite := by
  induction u with
  | empty => exact finite_empty
  | leaf s i => exact finite_singleton i
  | node p n c ih => exact finite_iUnion ih

lemma dense_codes : DenseRange fun u : {u : Tree // u.Admissible} => pt u.1 u.2 := by
  intro x
  rw [closure_subtype]
  have : (Subtype.val '' range fun u : {u : Tree // u.Admissible} => pt u.1 u.2) = finiteCodes := by
    ext y; constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u.1, u.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
  rw [this]; exact x.2

lemma eq_of_eq_codes {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : Omega → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ u (hu : u.Admissible), f (pt u hu) = g (pt u hu)) : f = g :=
  dense_codes.equalizer hf hg (by funext u; exact h u.1 u.2)

lemma restrictCode_apply {J : Finset ℕ+} {x : ℕ+ → Letter} {i : ℕ+} (hi : i ∈ J) :
    restrictCode J x i = x i := by simp [restrictCode, hi]

lemma restrictCode_apply_not {J : Finset ℕ+} {x : ℕ+ → Letter} {i : ℕ+} (hi : i ∉ J) :
    restrictCode J x i = OnePoint.infty := by simp [restrictCode, hi]

lemma support_subset_iff {u : Tree} {S : Set ℕ+} :
    u.support ⊆ S ↔ ∀ i ∉ S, u.code i = OnePoint.infty := by
  constructor
  · intro h i hi; exact (code_eq_infty _ _).2 fun h' => hi (h h')
  · intro h i hi; by_contra hc; exact (code_ne_infty _ _).2 hi (h i hc)

/-- A finite restriction of a point of `Ω` is the code of an admissible tree. -/
theorem exists_tree {x : ℕ+ → Letter} (hx : x ∈ Omega) (J : Finset ℕ+) :
    ∃ w : Tree, w.Admissible ∧ w.code = restrictCode J x := by
  classical
  obtain ⟨𝒱, h𝒱, hle⟩ := mem_closure_iff_ultrafilter.1 hx
  have h1 : ∀ y, ∃ w : Tree, y ∈ finiteCodes → w.Admissible ∧ w.code = y := fun y => by
    by_cases hy : y ∈ finiteCodes
    · obtain ⟨w, hw, h⟩ := hy; exact ⟨w, fun _ => ⟨hw, h⟩⟩
    · exact ⟨empty, fun h => absurd h hy⟩
  choose g hg using h1
  set J' := J.filter fun i => x i ≠ OnePoint.infty with hJ'
  have hg' : ∀ᶠ y in 𝒱, (g y).Admissible ∧ (g y).code = y := by
    filter_upwards [h𝒱] with y hy using hg y hy
  obtain ⟨w, hw, hs, _, hc⟩ := exists_conv_of_code 𝒱 J' (f := fun y => (g y).restrict J') (x := x)
    (fun i hi => (Finset.mem_filter.1 hi).2)
    (hg'.mono fun y hy => ⟨hy.1.restrict _, by rw [support_restrict]; exact inter_subset_right⟩)
    (fun i hi => by
      have h2 : Tendsto (fun y : ℕ+ → Letter => y i) 𝒱 (𝓝 (x i)) :=
        ((continuous_apply i).tendsto x).comp hle
      refine h2.congr' ?_
      filter_upwards [hg'] with y hy
      rw [code_restrict J' hy.1, restrictCode_apply hi, hy.2])
  refine ⟨w, hw, funext fun i => ?_⟩
  by_cases hi : i ∈ J
  · rw [restrictCode_apply hi]
    by_cases hxi : x i = OnePoint.infty
    · rw [hxi]; exact support_subset_iff.1 hs i (by simp [hJ', hxi])
    · exact hc i (by simp [hJ', hxi, hi])
  · rw [restrictCode_apply_not hi]; exact support_subset_iff.1 hs i (by simp [hJ', hi])

/-- The words that occur in admissible trees satisfy these conditions. -/
def GoodWord (w : Word) : Prop := ∀ k, 1 ≤ w.2 k ∧ 2 ≤ (w.1.2.get k).1 ∧ (w.1.2.get k).2 < (w.1.2.get k).1

lemma GoodWord.cons {n j : ℕ} {p : ℕ∞} {w : Word} (hp : 1 ≤ p) (hn : 2 ≤ n) (hj : j < n)
    (hw : GoodWord w) : GoodWord (Word.cons n j p w) := by
  obtain ⟨⟨s, l⟩, f⟩ := w
  intro k
  change Fin (l.length + 1) at k
  refine Fin.cases ⟨hp, hn, hj⟩ (fun k => hw k) k

lemma goodWord_code {u : Tree} (h : u.Admissible) : ∀ {i : ℕ+} {w : Word}, u.code i = w → GoodWord w := by
  induction u with
  | empty => intro i w hw; exact absurd hw.symm (OnePoint.coe_ne_infty _)
  | leaf s k =>
    intro i w hw
    by_cases hi : i = k
    · simp only [code, hi, if_true] at hw
      rw [← OnePoint.coe_injective hw]; exact fun k => k.elim0
    · simp only [code, hi, if_false] at hw; exact absurd hw.symm (OnePoint.coe_ne_infty _)
  | node p n c ih =>
    intro i w hw
    obtain ⟨j, w', hj, h1, h2⟩ := code_node_word h
      ((code_ne_infty _ _).1 (by rw [hw]; exact OnePoint.coe_ne_infty _))
    rw [h2] at hw
    rw [← OnePoint.coe_injective hw]
    exact GoodWord.cons h.1 h.2.1 j.2 (ih j (h.2.2.1 j) h1)

lemma goodWord {x : ℕ+ → Letter} (hx : x ∈ Omega) {i : ℕ+} {w : Word} (hw : x i = w) : GoodWord w := by
  obtain ⟨u, hu, hc⟩ := exists_tree hx {i}
  exact goodWord_code hu (i := i) (by rw [hc, restrictCode_apply (by simp), hw])

/-! ### Weights of words -/

lemma abs_weight (w : Word) : |w.weight| = ∏ k, slotWeight (w.2 k) (w.1.2.get k).1 := by
  rw [Word.weight, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => slotWeight_nonneg _ _)]
  split_ifs <;> simp

lemma GoodWord.abs_weight_pos {w : Word} (hw : GoodWord w) : 0 < |w.weight| := by
  rw [abs_weight]
  exact Finset.prod_pos fun k _ => slotWeight_pos _ (by have := (hw k).2.1; omega)

lemma GoodWord.abs_weight_le {w : Word} (hw : GoodWord w) : |w.weight| ≤ (5 / 8) ^ w.1.2.length := by
  rw [abs_weight]
  calc _ ≤ ∏ k : Fin w.1.2.length, (5 / 8 : ℝ) :=
        Finset.prod_le_prod₀ (fun k _ => slotWeight_nonneg _ _) fun k _ => slotWeight_le (hw k).1 (hw k).2.1
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma GoodWord.abs_weight_le' {w : Word} (hw : GoodWord w) (k : Fin w.1.2.length) :
    |w.weight| ≤ slotWeight (w.2 k) (w.1.2.get k).1 := by
  rw [abs_weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  refine mul_le_of_le_one_right (slotWeight_nonneg _ _) (Finset.prod_le_one₀ (fun k _ => slotWeight_nonneg _ _)
    fun k _ => (slotWeight_le (hw k).1 (hw k).2.1).trans (by norm_num))

lemma exists_slotWeight_lt {ε : ℝ} (hε : 0 < ε) : ∃ A : ℕ, ∀ n, A < n → ∀ p, 1 ≤ p → slotWeight p n < ε := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(7 / 8) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨A + 1, fun n hn p hp => lt_of_le_of_lt ?_ (hA n (by omega))⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [slotWeight, div_le_iff₀ hn0]
  refine ((min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le h2 (gainExponent_le hp))).trans
    (le_of_eq ?_)
  nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn0]; norm_num

/-- Words of `Ω` with weight bounded away from zero have finitely many shapes. -/
lemma finite_shapes {ε : ℝ} (hε : 0 < ε) : {s : Bool × List (ℕ × ℕ) | ∃ g, GoodWord ⟨s, g⟩ ∧
    ε ≤ |Word.weight ⟨s, g⟩|}.Finite := by
  obtain ⟨A, hA⟩ := exists_slotWeight_lt hε
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (5 / 8 : ℝ) < 1)
  have h1 : (univ ×ˢ {l : List (ℕ × ℕ) | l.length ≤ d ∧ ∀ x ∈ l, x ∈ (Iic A ×ˢ Iic A : Set (ℕ × ℕ))} :
      Set (Bool × List (ℕ × ℕ))).Finite := by
    refine Set.finite_univ.prod ?_
    have hfin : (Iic A ×ˢ Iic A : Set (ℕ × ℕ)).Finite := (finite_Iic A).prod (finite_Iic A)
    haveI := hfin.to_subtype
    refine (List.finite_length_le (Iic A ×ˢ Iic A : Set (ℕ × ℕ)) d).image (List.map Subtype.val) |>.subset ?_
    rintro l ⟨hl, hx⟩
    refine ⟨l.attach.map fun x => ⟨x.1, hx x.1 x.2⟩, ?_, ?_⟩
    · rw [mem_setOf_eq, List.length_map, List.length_attach]; exact hl
    · rw [List.map_map]; exact List.attach_map_subtype_val l
  refine h1.subset ?_
  rintro ⟨s, l⟩ ⟨g, hg, hge⟩
  refine ⟨mem_univ _, ?_, fun x hx => ?_⟩
  · by_contra hc
    have hc' : d ≤ l.length := by simp only [not_le] at hc; exact hc.le
    exact absurd (hge.trans hg.abs_weight_le) (not_le.2 (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc') hd))
  · obtain ⟨k, rfl⟩ := List.get_of_mem hx
    have h2 : (l.get k).1 ≤ A := by
      by_contra hc
      exact absurd (hge.trans (hg.abs_weight_le' k)) (not_le.2 (hA _ (not_le.1 hc) _ (hg k).1))
    exact ⟨h2, (hg k).2.2.le.trans h2⟩

lemma continuous_weight : Continuous Word.weight := by
  refine continuous_sigma fun s => ?_
  have h1 : Continuous fun a : Fin s.2.length → ℕ∞ => ∏ k, slotWeight (a k) (s.2.get k).1 :=
    continuous_finset_prod _ fun k _ => (continuous_slotWeight _).comp (continuous_apply k)
  exact (continuous_const (y := if s.1 then (1 : ℝ) else -1)).mul h1

/-- The complement of finitely many components is a neighborhood of absence. -/
lemma nhds_infty_of_finite {S : Set (Bool × List (ℕ × ℕ))} (hS : S.Finite) :
    ∀ᶠ y : Letter in 𝓝 OnePoint.infty, ∀ s g, y = ((⟨s, g⟩ : Word) : Letter) → s ∉ S := by
  have h1 : IsCompact (⋃ s ∈ S, range (Sigma.mk (β := fun s : Bool × List (ℕ × ℕ) => Fin s.2.length → ℕ∞) s)) :=
    hS.isCompact_biUnion fun s _ => isCompact_range continuous_sigmaMk
  have h2 : IsOpen ((fun w : Word => (w : Letter)) '' (⋃ s ∈ S, range
      (Sigma.mk (β := fun s : Bool × List (ℕ × ℕ) => Fin s.2.length → ℕ∞) s)))ᶜ :=
    (h1.image OnePoint.continuous_coe).isClosed.isOpen_compl
  filter_upwards [h2.mem_nhds OnePoint.infty_notMem_image_coe] with y hy s g hsg hs
  exact hy ⟨⟨s, g⟩, mem_biUnion hs ⟨g, rfl⟩, hsg.symm⟩

lemma continuous_coordF (i : ℕ+) : Continuous fun u : Omega => coordF i u := by
  rw [continuous_iff_continuousAt]
  intro u
  have hc : ContinuousAt (fun u : Omega => (u : ℕ+ → Letter) i) u :=
    ((continuous_apply i).comp continuous_subtype_val).continuousAt
  by_cases hu : (u : ℕ+ → Letter) i = OnePoint.infty
  · have h0 : coordF i u = 0 := by simp [coordF, hu]
    rw [ContinuousAt, h0, Metric.tendsto_nhds]
    intro ε hε
    have h1 := nhds_infty_of_finite (finite_shapes hε)
    rw [ContinuousAt, hu] at hc
    filter_upwards [hc.eventually h1] with v hv
    rw [Real.dist_eq, sub_zero]
    rcases hvi : (v : ℕ+ → Letter) i with _ | ⟨s, g⟩
    · have h2 : (v : ℕ+ → Letter) i = OnePoint.infty := hvi
      simpa [coordF, h2] using hε
    · have h2 : (v : ℕ+ → Letter) i = ((⟨s, g⟩ : Word) : Letter) := hvi
      have h3 := hv s g h2
      simp only [mem_setOf_eq, not_exists, not_and, not_le] at h3
      simp only [coordF, h2, OnePoint.elim_some]
      exact h3 g (goodWord v.2 h2)
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hu
    refine ContinuousAt.comp (g := fun y : Letter => y.elim 0 Word.weight) ?_ hc
    rw [← hw, OnePoint.continuousAt_coe]
    exact continuous_weight.continuousAt

lemma coordF_eq_zero_iff (i : ℕ+) (u : Omega) :
    coordF i u = 0 ↔ (u : ℕ+ → Letter) i = OnePoint.infty := by
  constructor
  · intro h
    by_contra hu
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hu
    have := (goodWord u.2 hw.symm).abs_weight_pos
    rw [coordF, ← hw, OnePoint.elim_some] at h
    simp [h] at this
  · intro h; simp [coordF, h]

/-! ### Restriction on `Ω` -/

lemma restrictCode_mem {x : ℕ+ → Letter} (hx : x ∈ Omega) (J : Finset ℕ+) : restrictCode J x ∈ Omega := by
  obtain ⟨w, hw, h⟩ := exists_tree hx J
  rw [← h]; exact code_mem hw

def restr (J : Finset ℕ+) (u : Omega) : Omega := ⟨restrictCode J u, restrictCode_mem u.2 J⟩

lemma continuous_restr (J : Finset ℕ+) : Continuous (restr J) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  by_cases hi : i ∈ J
  · simp only [restrictCode, hi, if_true]; exact (continuous_apply i).comp continuous_subtype_val
  · simp only [restrictCode, hi, if_false]; exact continuous_const

end C01
