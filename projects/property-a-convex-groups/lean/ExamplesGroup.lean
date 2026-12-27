import ExamplesSpace
import ExamplesLine
import ArtinFC

/-!
# Examples: groups

The infinite cyclic group acts on the real line and on the line graph. It satisfies the hypotheses
of Corollary 3.4 and of the first four clauses of Corollary 3.5. The free monoid with one generator
is a Garside category. The free group with two generators is an Artin group of type FC.
-/

open Set Metric CategoryTheory

namespace PropA.Examples

/-- The infinite cyclic group. -/
abbrev Zm : Type := Multiplicative ℤ

/-! ### The action on the real line -/

/-- The action by translations on the real line. -/
@[reducible] def actReal : MulAction Zm ℝ where
  smul g x := (g.toAdd : ℝ) + x
  one_smul x := by show ((0 : ℤ) : ℝ) + x = x; simp
  mul_smul g h x := by
    show ((g.toAdd + h.toAdd : ℤ) : ℝ) + x = (g.toAdd : ℝ) + ((h.toAdd : ℝ) + x)
    push_cast; ring

lemma finite_toAdd {S : Set Zm} (N : ℤ) (h : ∀ g ∈ S, |g.toAdd| ≤ N) : S.Finite := by
  refine Set.Finite.of_injOn (f := Multiplicative.toAdd) (t := Icc (-N) N) (fun g hg => ?_)
    Multiplicative.toAdd.injective.injOn (Set.finite_Icc _ _)
  exact abs_le.1 (h g hg)

/-- The hypotheses of Corollary 3.4 hold for the integers and the real line. -/
theorem corollary_3_4_example : letI := actReal
    IsIsometricSMul Zm ℝ ∧ MetricallyProper Zm ℝ ∧ BoundedGeometry ℝ ∧ CoarselyConvex ℝ := by
  let _ := actReal
  refine ⟨⟨fun g => Isometry.of_dist_eq fun x y => ?_⟩, fun x r => ?_, boundedGeometry_real,
    coarselyConvex_real⟩
  · show dist ((g.toAdd : ℝ) + x) ((g.toAdd : ℝ) + y) = dist x y
    exact dist_add_left _ _ _
  · refine finite_toAdd ⌈r⌉ fun g hg => ?_
    have hg : dist x ((g.toAdd : ℝ) + x) ≤ r := hg
    rw [Real.dist_eq, show x - ((g.toAdd : ℝ) + x) = -(g.toAdd : ℝ) by ring, abs_neg] at hg
    have : ((|g.toAdd| : ℤ) : ℝ) ≤ ((⌈r⌉ : ℤ) : ℝ) := by
      push_cast; exact hg.trans (Int.le_ceil r)
    exact_mod_cast this

theorem int_isCoarselyConvexGroup : IsCoarselyConvexGroup.{0, 0} Zm := by
  let _ := actReal
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, actReal, coarselyConvex_real,
    corollary_3_4_example.1, fun K hK => ?_, Icc 0 1, isCompact_Icc, ?_⟩
  · obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    refine finite_toAdd ⌈2 * C⌉ fun g hg => ?_
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hg
    have h1 : |x| ≤ C := hC x hx
    have h2 : |(g.toAdd : ℝ) + x| ≤ C := hC _ hy
    have h3 : |(g.toAdd : ℝ)| ≤ 2 * C := by
      calc |(g.toAdd : ℝ)| = |((g.toAdd : ℝ) + x) - x| := by congr 1; ring
        _ ≤ |(g.toAdd : ℝ) + x| + |x| := abs_sub _ _
        _ ≤ 2 * C := by linarith
    have : ((|g.toAdd| : ℤ) : ℝ) ≤ ((⌈2 * C⌉ : ℤ) : ℝ) := by
      push_cast; exact h3.trans (Int.le_ceil _)
    exact_mod_cast this
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨Multiplicative.ofAdd ⌊x⌋, x - ⌊x⌋, ?_, ?_⟩
    · constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
    · show ((⌊x⌋ : ℤ) : ℝ) + (x - ⌊x⌋) = x
      ring

/-! ### The action on the line graph -/

/-- The action by translations on the integers. -/
@[reducible] def actInt : MulAction Zm ℤ where
  smul g x := g.toAdd + x
  one_smul x := zero_add x
  mul_smul g h x := add_assoc g.toAdd h.toAdd x

lemma proper_line : letI := actInt; IsProperOnVertices Zm ℤ := by
  let _ := actInt
  intro v w
  refine (Set.finite_singleton (Multiplicative.ofAdd (w - v))).subset fun g hg => ?_
  have hg : g.toAdd + v = w := hg
  show g = Multiplicative.ofAdd (w - v)
  rw [← hg, add_sub_cancel_right]; rfl

lemma orbit_line : letI := actInt; ∀ v : ℤ, ∃ w ∈ ({0} : Set ℤ), ∃ g : Zm, v = g • w := by
  let _ := actInt
  exact fun v => ⟨0, rfl, Multiplicative.ofAdd v, (add_zero v).symm⟩

lemma adj_line {a b : ℤ} (g : Zm) (h : line.Adj a b) : line.Adj (g.toAdd + a) (g.toAdd + b) := by
  rcases h with h | h
  · exact Or.inl (by rw [h]; ring)
  · exact Or.inr (by rw [h]; ring)

theorem int_isHellyGroup : IsHellyGroup.{0, 0} Zm := by
  let _ := actInt
  refine ⟨ℤ, line, actInt, line_isHelly, fun g v w h => adj_line g h, proper_line,
    ⟨{0}, Set.finite_singleton _, orbit_line⟩, {(0, 1), (0, -1)}, Set.toFinite _, ?_⟩
  rintro v w (h | h)
  · refine ⟨(0, 1), Or.inl rfl, Multiplicative.ofAdd v, ?_⟩
    show (v, w) = (v + 0, v + 1)
    rw [h, add_zero]
  · refine ⟨(0, -1), Or.inr rfl, Multiplicative.ofAdd v, ?_⟩
    show (v, w) = (v + 0, v + -1)
    rw [h, add_zero]; congr 1; ring

theorem int_isSystolicGroup : IsSystolicGroup.{0, 0} Zm := by
  classical
  let _ := actInt
  have himg : ∀ (g : Zm) (a b : ℤ) (s : Finset ℤ), s ⊆ {a, b} →
      s.image (g • ·) ⊆ {g.toAdd + a, g.toAdd + b} := by
    intro g a b s h x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := h hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    exact this.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl
  refine ⟨ℤ, graphSimplicial line, actInt, graphSimplicial_isSystolic line_isTree, ?_, proper_line,
    {s | s ∈ (graphSimplicial line).faces ∧ s ⊆ {0, 1}}, ?_, fun s hs => hs.1, ?_⟩
  · rintro g s ⟨h1, v, w, h, h2⟩
    refine ⟨by convert h1.image (g • ·), g.toAdd + v, g.toAdd + w, h.imp (fun h => by rw [h])
      (adj_line g), ?_⟩
    have := himg g v w s (by convert h2)
    convert this
  · refine (Finset.finite_toSet ({0, 1} : Finset ℤ).powerset).subset fun s hs => ?_
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2)
  · rintro s ⟨h1, v, w, h, h2⟩
    -- move the smaller vertex to zero
    have key : ∀ a : ℤ, s ⊆ {a, a + 1} → ∃ t ∈ {s | s ∈ (graphSimplicial line).faces ∧
        s ⊆ ({0, 1} : Finset ℤ)}, ∃ g : Zm, s = t.image (g • ·) := by
      intro a ha
      have h3 := himg (Multiplicative.ofAdd (-a)) a (a + 1) s ha
      have h4 : s.image (Multiplicative.ofAdd (-a) • ·) ⊆ ({0, 1} : Finset ℤ) := by
        refine h3.trans ?_
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, toAdd_ofAdd] at hx ⊢
        omega
      refine ⟨_, ⟨⟨h1.image _, 0, 1, Or.inr (Or.inl rfl), by convert h4⟩, h4⟩,
        Multiplicative.ofAdd a, ?_⟩
      rw [Finset.image_image]
      have : ((Multiplicative.ofAdd a • ·) ∘ (Multiplicative.ofAdd (-a) • ·) : ℤ → ℤ) = id := by
        funext x
        show a + (-a + x) = x
        ring
      rw [this, Finset.image_id]
    have h2 : s ⊆ ({v, w} : Finset ℤ) := by convert h2
    suffices h5 : ∃ t ∈ {s | s ∈ (graphSimplicial line).faces ∧ s ⊆ ({0, 1} : Finset ℤ)}, ∃ g : Zm,
        s = t.image (g • ·) by
      obtain ⟨t, h6, g, h7⟩ := h5
      refine ⟨t, h6, g, h7.trans ?_⟩
      congr 1; exact Subsingleton.elim _ _
    rcases h with rfl | h | h
    · exact key v fun x hx => by
        have := h2 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        omega
    · exact key v fun x hx => by
        have := h2 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        omega
    · exact key w fun x hx => by
        have := h2 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        omega

/-- The action on the oriented edges of the line. -/
@[reducible] def actDart : MulAction Zm line.Dart where
  smul g d := ⟨(g.toAdd + d.fst, g.toAdd + d.snd), adj_line g d.adj⟩
  one_smul _ := SimpleGraph.Dart.ext _ _ (Prod.ext (zero_add _) (zero_add _))
  mul_smul g h _ := SimpleGraph.Dart.ext _ _ (Prod.ext (add_assoc g.toAdd h.toAdd _)
    (add_assoc g.toAdd h.toAdd _))

theorem int_isQuadricGroup : IsQuadricGroup.{0, 0} Zm := by
  let _ := actInt
  refine ⟨ℤ, graphComplex line, actInt,
    { dart := actDart
      face := { smul := fun _ f => f, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
      src_smul := fun _ _ => rfl
      rev_smul := fun _ _ => rfl
      len_smul := fun _ f => f.elim
      bd_smul := fun _ f => f.elim }, graphComplex_isQuadric line_isTree, proper_line,
    ⟨{0}, Set.finite_singleton _, orbit_line⟩, ?_, ⟨∅, Set.finite_empty, fun f => f.elim⟩⟩
  refine ⟨{⟨(0, 1), Or.inl rfl⟩, ⟨(0, -1), Or.inr rfl⟩}, Set.toFinite _, ?_⟩
  rintro ⟨⟨v, w⟩, h | h⟩
  · refine ⟨_, Or.inl rfl, Multiplicative.ofAdd v, SimpleGraph.Dart.ext _ _ ?_⟩
    show (v, w) = (v + 0, v + 1)
    have h : w = v + 1 := h
    rw [h, add_zero]
  · refine ⟨_, Or.inr rfl, Multiplicative.ofAdd v, SimpleGraph.Dart.ext _ _ ?_⟩
    show (v, w) = (v + 0, v + -1)
    have h : v = w + 1 := h
    rw [h, add_zero]; congr 1; ring

/-! ### A Garside category -/

/-- The free monoid with one generator, as a category with one object. -/
abbrev NatCat : Type := SingleObj (Multiplicative ℕ)

/-- The length of a morphism. -/
def natLen {x y : NatCat} (f : x ⟶ y) : ℕ := Multiplicative.toAdd (show Multiplicative ℕ from f)

lemma natLen_comp {x y z : NatCat} (f : x ⟶ y) (g : y ⟶ z) :
    natLen (f ≫ g) = natLen f + natLen g := Nat.add_comm _ _

lemma natLen_inj {x y : NatCat} {f g : x ⟶ y} (h : natLen f = natLen g) : f = g := h

/-- The morphism of length `n`. -/
def natHom (x y : NatCat) (n : ℕ) : x ⟶ y := Multiplicative.ofAdd n

lemma natLen_natHom (x y : NatCat) (n : ℕ) : natLen (natHom x y n) = n := rfl

lemma nat_lattice {α : Type} (l : α → ℕ) (hl : ∀ n, ∃ a, l a = n) (r : α → α → Prop)
    (hr : ∀ a b, r a b ↔ l a ≤ l b) : HasLattice r := by
  intro a b
  obtain ⟨m, hm⟩ := hl (min (l a) (l b))
  obtain ⟨j, hj⟩ := hl (max (l a) (l b))
  simp only [hr]
  exact ⟨⟨m, by omega, by omega, fun c h1 h2 => by omega⟩, j, by omega, by omega,
    fun c h1 h2 => by omega⟩

/-- The Garside structure: the Garside element is the generator. -/
def natGarside : GarsideStructure NatCat where
  φ := 𝟭 _
  ψ := 𝟭 _
  φ_ψ := rfl
  ψ_φ := rfl
  Δ := { app := fun x => natHom x x 1
         naturality := fun x y f => natLen_inj (by
           rw [natLen_comp, natLen_comp]; exact Nat.add_comm _ _) }
  len := natLen
  len_comp := natLen_comp
  len_eq_zero := by
    rintro ⟨⟩ ⟨⟩ f
    exact ⟨fun h => ⟨rfl, natLen_inj h⟩, fun ⟨_, h⟩ => by rw [h]; rfl⟩
  cancel a f g b h := natLen_inj (by
    have := congrArg natLen h
    simp only [natLen_comp] at this
    omega)
  atom_simple := by
    intro x y f h1 h2
    have h3 := h2 x (natHom x x 1) (natHom x y (natLen f - 1)) (natLen_inj (by
      rw [natLen_comp, natLen_natHom, natLen_natHom]; omega))
    rw [natLen_natHom, natLen_natHom] at h3
    refine ⟨natHom y x 0, natLen_inj ?_⟩
    rw [natLen_comp]
    show natLen f + 0 = 1
    omega
  lattice_from x := by
    refine nat_lattice (fun f => natLen f.2) (fun n => ⟨⟨x, natHom x x n⟩, rfl⟩) _ fun f g => ?_
    constructor
    · rintro ⟨h, h1⟩
      show natLen f.2 ≤ natLen g.2
      rw [← h1, natLen_comp]; omega
    · intro h
      have h : natLen f.2 ≤ natLen g.2 := h
      exact ⟨natHom _ _ (natLen g.2 - natLen f.2), natLen_inj (by
        rw [natLen_comp, natLen_natHom]; omega)⟩
  lattice_to x := by
    refine nat_lattice (fun f => natLen f.2) (fun n => ⟨⟨x, natHom x x n⟩, rfl⟩) _ fun f g => ?_
    constructor
    · rintro ⟨h, h1⟩
      show natLen f.2 ≤ natLen g.2
      rw [← h1, natLen_comp]; omega
    · intro h
      have h : natLen f.2 ≤ natLen g.2 := h
      exact ⟨natHom _ _ (natLen g.2 - natLen f.2), natLen_inj (by
        rw [natLen_comp, natLen_natHom]; omega)⟩

theorem natGarside_finiteType : natGarside.FiniteType := by
  refine Finite.of_injective (β := Fin 2) (fun f => ⟨natLen f.1.2.2, ?_⟩) ?_
  · obtain ⟨⟨x, y, f⟩, f', h⟩ := f
    have := congrArg natLen h
    rw [natLen_comp] at this
    have h1 : natLen (natGarside.Δ.app x) = 1 := rfl
    show natLen f < 2
    dsimp only at this
    omega
  · rintro ⟨⟨⟨⟩, ⟨⟩, f⟩, hf⟩ ⟨⟨⟨⟩, ⟨⟩, g⟩, hg⟩ h
    have h : natLen f = natLen g := congrArg Fin.val h
    obtain rfl : f = g := natLen_inj h
    rfl

theorem isWeakGarside_example : IsWeakGarsideGroupOfFiniteType.{0, 0}
    (FreeGroupoid.mk (SingleObj.star (Multiplicative ℕ)) ⟶
      FreeGroupoid.mk (SingleObj.star (Multiplicative ℕ))) :=
  ⟨NatCat, inferInstance, natGarside, natGarside_finiteType, _, ⟨MulEquiv.refl _⟩⟩

/-! ### The free group with two generators -/

/-- The Coxeter matrix with two generators and the label `∞`. -/
def freeMatrix : CoxeterMatrix (Fin 2) where
  M := !![1, 0; 0, 1]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- The Artin group of this matrix has no relators, so it is the free group. -/
theorem artinRelators_freeMatrix : artinRelators freeMatrix = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨s, t, h1, h2, -⟩
  apply h2
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl h1 | rfl

/-- A Coxeter group with at most one generator is finite. -/
lemma finite_coxeter_of_subsingleton {B : Type} [Subsingleton B] [Finite B] (M : CoxeterMatrix B) :
    Finite M.Group := by
  have h : ∀ w : M.Group, ∃ o : Option B, w = o.elim 1 M.toCoxeterSystem.simple := by
    intro w
    refine M.toCoxeterSystem.simple_induction_left
      (p := fun w => ∃ o : Option B, w = o.elim 1 M.toCoxeterSystem.simple) w ⟨none, rfl⟩ ?_
    rintro w i ⟨_ | j, rfl⟩
    · exact ⟨some i, mul_one _⟩
    · obtain rfl : i = j := Subsingleton.elim _ _
      exact ⟨none, M.toCoxeterSystem.simple_mul_simple_self i⟩
  exact Finite.of_surjective (fun o : Option B => o.elim 1 M.toCoxeterSystem.simple) fun w => by
    obtain ⟨o, h⟩ := h w; exact ⟨o, h.symm⟩

theorem isTypeFC_freeMatrix : IsTypeFC freeMatrix := by
  intro T hT
  have hsub : Subsingleton T := ⟨fun s t => by
    by_contra h
    have h1 := hT s s.2 t t.2
    apply h1
    have h2 : (s : Fin 2) ≠ t := fun e => h (Subtype.ext e)
    generalize (s : Fin 2) = a at h2
    generalize (t : Fin 2) = b at h2
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h2 | rfl⟩
  exact finite_coxeter_of_subsingleton _

end PropA.Examples
