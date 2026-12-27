import GroupGeo

/-!
# Hyperconvex metrics from lattices with a shift

`ShiftLattice P`: an order on `P` with joins and an order automorphism `D` with `f ≤ D f`, such that
the intervals `[D⁻ⁿ f, Dⁿ f]` exhaust `P` and are uniformly finite. The least `n` with
`f ≤ Dⁿ g` and `g ≤ Dⁿ f` is a metric whose balls are order intervals. It is hyperconvex.
-/

open Set Metric

universe u v w

namespace PropA

/-- A partial order with joins and a shift `D`. -/
structure ShiftLattice (P : Type v) where
  le : P → P → Prop
  refl : ∀ f, le f f
  trans : ∀ {f g h}, le f g → le g h → le f h
  antisymm : ∀ {f g}, le f g → le g f → f = g
  join : ∀ f g, ∃ j, le f j ∧ le g j ∧ ∀ h, le f h → le g h → le j h
  D : P → P
  mono : ∀ {f g}, le f g → le (D f) (D g)
  mono' : ∀ {f g}, le (D f) (D g) → le f g
  surj : Function.Surjective D
  le_D : ∀ f, le f (D f)
  conn : ∀ f g, ∃ n : ℕ, le f (D^[n] g)
  fin_one : ∃ M : ℕ, ∀ f, {g | le f g ∧ le g (D f)}.encard ≤ M

namespace ShiftLattice

variable {P : Type v} (L : ShiftLattice P)

lemma mono_iter (n : ℕ) {f g : P} (h : L.le f g) : L.le (L.D^[n] f) (L.D^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact L.mono ih

lemma mono_iter' (n : ℕ) {f g : P} (h : L.le (L.D^[n] f) (L.D^[n] g)) : L.le f g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h; exact ih (L.mono' h)

lemma le_iter (n : ℕ) (f : P) : L.le f (L.D^[n] f) := by
  induction n with
  | zero => exact L.refl f
  | succ n ih => rw [Function.iterate_succ_apply']; exact L.trans ih (L.le_D _)

lemma iter_le_iter {m n : ℕ} (h : m ≤ n) (f : P) : L.le (L.D^[m] f) (L.D^[n] f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Function.iterate_add_apply]
  exact L.le_iter k _

/-- The intervals `[f, Dᵐ f]` are uniformly finite. -/
lemma fin_interval (m : ℕ) : ∃ M : ℕ, ∀ f, {g | L.le f g ∧ L.le g (L.D^[m] f)}.encard ≤ M := by
  induction m with
  | zero =>
    refine ⟨1, fun f => (encard_le_encard fun g hg => ?_).trans (encard_singleton f).le⟩
    exact L.antisymm hg.2 hg.1
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨S, hS⟩ := L.fin_one
    refine ⟨M * S, fun f => ?_⟩
    have hf : {h | L.le (L.D f) h ∧ L.le h (L.D^[m] (L.D f))}.Finite :=
      finite_of_encard_le_coe (hM (L.D f))
    have hS' : ∀ h, {g | L.le g h ∧ L.le h (L.D g)}.encard ≤ S := fun h => by
      obtain ⟨k, rfl⟩ := L.surj h
      have h1 : {g | L.le g (L.D k) ∧ L.le (L.D k) (L.D g)} ⊆ {g | L.le k g ∧ L.le g (L.D k)} :=
        fun g hg => ⟨L.mono' hg.2, hg.1⟩
      exact (encard_le_encard h1).trans (hS k)
    have hsub : {g | L.le f g ∧ L.le g (L.D^[m + 1] f)} ⊆
        ⋃ h ∈ hf.toFinset, {g | L.le g h ∧ L.le h (L.D g)} := by
      rintro g ⟨h1, h2⟩
      obtain ⟨j, j1, j2, j3⟩ := L.join g (L.D f)
      refine mem_biUnion (x := j) ?_ ⟨j1, j3 _ (L.le_D g) (L.mono h1)⟩
      exact hf.mem_toFinset.2 ⟨j2, j3 _ h2 (L.le_iter m _)⟩
    have hU : ∀ s : Finset P, (⋃ h ∈ s, {g | L.le g h ∧ L.le h (L.D g)}).encard ≤ s.card * S := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
        refine (encard_union_le _ _).trans ((add_le_add (hS' a) ihs).trans (le_of_eq ?_))
        push_cast; ring
    refine (encard_le_encard hsub).trans ((hU _).trans ?_)
    have h1 : hf.toFinset.card ≤ M := by
      have := hM (L.D f)
      rw [hf.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    exact_mod_cast Nat.mul_le_mul_right S h1

lemma fin (n : ℕ) : ∃ M : ℕ, ∀ f, {g | L.le f (L.D^[n] g) ∧ L.le g (L.D^[n] f)}.encard ≤ M := by
  obtain ⟨M, hM⟩ := L.fin_interval (n + n)
  refine ⟨M, fun f => ?_⟩
  obtain ⟨k, rfl⟩ := L.surj.iterate n f
  have h1 : {g | L.le (L.D^[n] k) (L.D^[n] g) ∧ L.le g (L.D^[n] (L.D^[n] k))} ⊆
      {g | L.le k g ∧ L.le g (L.D^[n + n] k)} := fun g hg => by
    refine ⟨L.mono_iter' n hg.1, ?_⟩
    rw [Function.iterate_add_apply]
    exact hg.2
  exact (encard_le_encard h1).trans (hM k)

/-- `f` and `g` are within `n` shifts of each other. -/
def Near (n : ℕ) (f g : P) : Prop := L.le f (L.D^[n] g) ∧ L.le g (L.D^[n] f)

variable {L}

lemma Near.mono {m n : ℕ} (h : m ≤ n) {f g : P} (hf : L.Near m f g) : L.Near n f g :=
  ⟨L.trans hf.1 (L.iter_le_iter h g), L.trans hf.2 (L.iter_le_iter h f)⟩

variable (L)

lemma exists_near (f g : P) : ∃ n, L.Near n f g := by
  obtain ⟨m, hm⟩ := L.conn f g
  obtain ⟨n, hn⟩ := L.conn g f
  exact ⟨max m n, L.trans hm (L.iter_le_iter (le_max_left _ _) g),
    L.trans hn (L.iter_le_iter (le_max_right _ _) f)⟩

open scoped Classical in
/-- The least number of shifts between `f` and `g`. -/
noncomputable def d (f g : P) : ℕ := Nat.find (L.exists_near f g)

lemma near_d (f g : P) : L.Near (L.d f g) f g := by
  classical exact Nat.find_spec (L.exists_near f g)

lemma d_le_iff {n : ℕ} {f g : P} : L.d f g ≤ n ↔ L.Near n f g := by
  classical
  exact ⟨fun h => (L.near_d f g).mono h, fun h => Nat.find_min' (L.exists_near f g) h⟩

/-- The metric of a shift lattice. -/
noncomputable abbrev metric : MetricSpace P where
  dist f g := L.d f g
  dist_self f := by
    have : L.d f f ≤ 0 := L.d_le_iff.2 ⟨L.refl f, L.refl f⟩
    exact_mod_cast Nat.le_zero.1 this
  dist_comm f g := by
    have h : ∀ f g, L.d f g ≤ L.d g f := fun f g => L.d_le_iff.2 (L.near_d g f).symm
    exact_mod_cast le_antisymm (h f g) (h g f)
  dist_triangle f g h := by
    have h1 := L.near_d f g
    have h2 := L.near_d g h
    have : L.d f h ≤ L.d f g + L.d g h := by
      refine L.d_le_iff.2 ⟨?_, ?_⟩
      · rw [Function.iterate_add_apply]
        exact L.trans h1.1 (L.mono_iter _ h2.1)
      · rw [add_comm, Function.iterate_add_apply]
        exact L.trans h2.2 (L.mono_iter _ h1.2)
    exact_mod_cast this
  eq_of_dist_eq_zero {f g} h := by
    have h0 : L.d f g = 0 := by exact_mod_cast h
    have := L.near_d f g
    rw [h0] at this
    exact L.antisymm this.1 this.2

theorem ulf : @UniformlyLocallyFinite P L.metric := by
  let _ := L.metric
  intro r
  obtain ⟨M, hM⟩ := L.fin ⌊r⌋₊
  refine ⟨M, fun f => (encard_le_encard ?_).trans (hM f)⟩
  intro g hg
  have h1 : (L.d g f : ℝ) ≤ r := hg
  have h2 := L.d_le_iff.1 (Nat.le_floor h1)
  exact ⟨h2.2, h2.1⟩

theorem hyperconvex [Nonempty P] : @Hyperconvex P L.metric 1 := by
  let _ := L.metric
  intro ι z r hr hz
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨Classical.arbitrary P, fun i => (hι.false i).elim⟩
  set n : ι → ℕ := fun i => ⌈r i⌉₊
  -- the lower ends of the balls
  have hsurj : ∀ i, ∃ l, L.D^[n i] l = z i := fun i => L.surj.iterate (n i) (z i)
  choose l hl using hsurj
  have hle : ∀ i j, L.le (l i) (L.D^[n j] (z j)) := fun i j => by
    have h1 : (L.d (z i) (z j) : ℝ) ≤ r i + r j := hz i j
    have h2 : L.d (z i) (z j) ≤ n i + n j := by
      have := Nat.le_ceil (r i)
      have := Nat.le_ceil (r j)
      exact_mod_cast (by linarith : (L.d (z i) (z j) : ℝ) ≤ (n i : ℝ) + n j)
    have h3 := (L.d_le_iff.1 h2).1
    rw [Function.iterate_add_apply] at h3
    nth_rewrite 1 [← hl i] at h3
    exact L.mono_iter' _ h3
  -- a maximal element above `l i₀` and below all upper ends
  let J : Set P := {q | L.le (l i₀) q ∧ ∀ j, L.le q (L.D^[n j] (z j))}
  have hJ : J.Finite := by
    obtain ⟨M, hM⟩ := L.fin (n i₀)
    refine (finite_of_encard_le_coe (hM (z i₀))).subset fun q hq => ⟨?_, hq.2 i₀⟩
    rw [← hl i₀]
    exact L.mono_iter _ hq.1
  let _ : PartialOrder P :=
    { le := L.le, le_refl := L.refl, le_trans := fun _ _ _ => L.trans,
      le_antisymm := fun _ _ => L.antisymm }
  obtain ⟨q, hq, hmax⟩ := hJ.exists_maximal ⟨l i₀, L.refl _, hle i₀⟩
  refine ⟨q, fun i => ?_⟩
  obtain ⟨j, h1, h2, h3⟩ := L.join q (l i)
  have hjJ : j ∈ J := ⟨L.trans hq.1 h1, fun k => h3 _ (hq.2 k) (hle i k)⟩
  have h4 : L.le (l i) q := L.trans h2 (hmax hjJ h1)
  have h5 : L.d (z i) q ≤ n i := by
    refine L.d_le_iff.2 ⟨?_, hq.2 i⟩
    rw [← hl i]
    exact L.mono_iter _ h4
  have h6 : (L.d (z i) q : ℝ) ≤ n i := by exact_mod_cast h5
  exact h6.trans (Nat.ceil_lt_add_one (hr i)).le

/-- A group that acts freely by automorphisms of a shift lattice is exact. -/
theorem exactGroup {G : Type u} [Group G] [Nonempty P] [MulAction G P]
    (hle : ∀ (g : G) {p q : P}, L.le p q → L.le (g • p) (g • q))
    (hD : ∀ (g : G) (p : P), L.D (g • p) = g • L.D p) (hfree : ∀ (g : G) (p : P), g • p = p → g = 1) :
    GroupPropertyA G ∧ ExactGroup.{u, w} G := by
  let _ := L.metric
  have hDn : ∀ (g : G) (n : ℕ) (p : P), L.D^[n] (g • p) = g • L.D^[n] p := fun g n p => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hD, Function.iterate_succ_apply']
  have hd : ∀ (g : G) (p q : P), L.d (g • p) (g • q) ≤ L.d p q := fun g p q => by
    have h := L.near_d p q
    refine L.d_le_iff.2 ⟨?_, ?_⟩ <;> rw [hDn]
    exacts [hle g h.1, hle g h.2]
  have hs : IsIsometricSMul G P := ⟨fun g => Isometry.of_dist_eq fun p q => by
    show (L.d (g • p) (g • q) : ℝ) = L.d p q
    have h1 := hd g p q
    have h2 := hd g⁻¹ (g • p) (g • q)
    rw [inv_smul_smul, inv_smul_smul] at h2
    exact_mod_cast le_antisymm h1 h2⟩
  have hZ := L.ulf
  have hG : MetricallyProper G P := fun p r => by
    have hinj : InjOn (fun g : G => g • p) {g : G | dist p (g • p) ≤ r} := fun g _ h _ e => by
      have : (h⁻¹ * g) • p = p := by
        rw [mul_smul, show g • p = h • p from e, inv_smul_smul]
      exact (inv_mul_eq_one.1 (hfree _ _ this)).symm
    refine Finite.of_finite_image ((hZ.finite p r).subset ?_) hinj
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_closedBall, dist_comm]; exact hg
  have := hG.countable
  have hnet : IsNet 0 (univ : Set P) := fun x => ⟨x, mem_closedBall_self le_rfl, mem_univ x⟩
  have hB : BoundedGeometry P := ⟨0, univ, hnet, fun r => by
    obtain ⟨M, hM⟩ := hZ r
    refine ⟨M, fun x => ?_⟩
    rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard ?_).trans (hM x)
    rintro _ ⟨y, hy, rfl⟩
    exact hy⟩
  exact (spaceConclusion_of_radial le_rfl (by norm_num : (0 : ℝ) ≤ 2 * 1)
    (lemma_3_1 P 1 zero_le_one L.hyperconvex) hB).properAction G hG

end ShiftLattice

end PropA
