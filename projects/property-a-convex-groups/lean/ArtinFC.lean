import Spherical
import Amalgam

/-!
# Artin groups of type FC are exact

Induction on the number of generators. If a label is `∞`, then the group is an amalgamated product
of two parabolic subgroups. If no label is `∞`, then the Coxeter group is finite.
-/

open List Monoid Monoid.PushoutI

universe u v w

namespace PropA

section Maps

variable {B : Type u} (M : CoxeterMatrix B)

/-- A homomorphism from an Artin group, given on the generators. -/
def artinLift {N : Type*} [Group N] (f : B → N) (hf : ∀ s t, s ≠ t → M s t ≠ 0 →
    ((altWord s t (M s t)).map f).prod = ((altWord t s (M s t)).map f).prod) : ArtinGroup M →* N :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨s, t, hst, h0, rfl⟩
    rw [map_mul, map_inv, map_list_prod, map_list_prod, map_map, map_map, mul_inv_eq_one]
    have h1 : ⇑(FreeGroup.lift f) ∘ FreeGroup.of = f := by ext1 i; simp
    rw [h1]
    exact hf s t hst h0)

@[simp] lemma artinLift_of {N : Type*} [Group N] (f : B → N) (hf) (s : B) :
    artinLift M f hf (PresentedGroup.of s) = f s := PresentedGroup.toGroup.of _

lemma map_altWord {A N : Type*} (f : A → N) (s t : A) (m : ℕ) :
    (altWord s t m).map f = altWord (f s) (f t) m := by
  induction m generalizing s t with
  | zero => rfl
  | succ m ih => rw [altWord, altWord, map_cons, ih]

/-- The map between the Artin groups of two sets of generators. -/
def artinMap {S T : Set B} (h : S ⊆ T) :
    ArtinGroup (restrictMatrix M S) →* ArtinGroup (restrictMatrix M T) :=
  artinLift _ (fun s => PresentedGroup.of ⟨s.1, h s.2⟩) (by
    intro s t hst h0
    have := artin_braid (restrictMatrix M T) (s := ⟨s.1, h s.2⟩) (t := ⟨t.1, h t.2⟩)
      (fun e => hst (Subtype.ext (Subtype.mk.inj e))) h0
    rw [map_altWord, map_altWord] at this ⊢
    exact this)

@[simp] lemma artinMap_of {S T : Set B} (h : S ⊆ T) (s : S) :
    artinMap M h (PresentedGroup.of s) = PresentedGroup.of ⟨s.1, h s.2⟩ := artinLift_of _ _ _ _

lemma artinMap_injective {S T : Set B} (h : S ⊆ T) : Function.Injective (artinMap M h) := by
  have e : (artinInclusion M T).comp (artinMap M h) = artinInclusion M S :=
    PresentedGroup.ext fun s => by simp
  have h1 := artinInclusion_injective M S
  rw [← e] at h1
  exact Function.Injective.of_comp (f := artinInclusion M T) h1

end Maps

section Split

variable {B : Type u} (M : CoxeterMatrix B) (a b : B)

/-- The two sets of generators: all except `a`, and all except `b`. -/
def side (i : Bool) : Set B := if i then {a}ᶜ else {b}ᶜ

lemma inter_subset (i : Bool) : ({a}ᶜ ∩ {b}ᶜ : Set B) ⊆ side a b i := by
  cases i
  · exact Set.inter_subset_right
  · exact Set.inter_subset_left

/-- The maps of the common subgroup to the two sides. -/
def sideMap (i : Bool) : ArtinGroup (restrictMatrix M ({a}ᶜ ∩ {b}ᶜ)) →*
    ArtinGroup (restrictMatrix M (side a b i)) := artinMap M (inter_subset a b i)

/-- The Artin group embeds in the amalgamated product if `a` and `b` have the label `∞`. -/
theorem exists_embedding (hab : a ≠ b) (h0 : M a b = 0) :
    ∃ f : ArtinGroup M →* PushoutI (sideMap M a b), Function.Injective f := by
  classical
  let φ := sideMap M a b
  -- the image of a generator from a side that contains it
  let g : ∀ i (s : B), s ∈ side a b i → PushoutI φ := fun i s hs =>
    of (φ := φ) i (PresentedGroup.of ⟨s, hs⟩)
  have hg : ∀ i j s (hi : s ∈ side a b i) (hj : s ∈ side a b j), g i s hi = g j s hj := by
    intro i j s hi hj
    by_cases hij : i = j
    · subst hij; rfl
    have hs : s ∈ ({a}ᶜ ∩ {b}ᶜ : Set B) := by
      cases i <;> cases j <;> first | exact absurd rfl hij | exact ⟨by assumption, by assumption⟩
    have key : ∀ i (hi : s ∈ side a b i), g i s hi =
        base φ (PresentedGroup.of (⟨s, hs⟩ : ({a}ᶜ ∩ {b}ᶜ : Set B))) := fun i hi => by
      rw [← of_apply_eq_base φ i]
      exact (congrArg (of (φ := φ) i) (artinMap_of M (inter_subset a b i) ⟨s, hs⟩)).symm
    rw [key, key]
  have hmem : ∀ s, ∃ i, s ∈ side a b i := fun s => by
    by_cases h : s = a
    · exact ⟨false, fun h' => hab (h.symm.trans h')⟩
    · exact ⟨true, h⟩
  choose c hc using hmem
  -- two generators with a finite label are on a common side
  have hcommon : ∀ s t, s ≠ t → M s t ≠ 0 → ∃ i, s ∈ side a b i ∧ t ∈ side a b i := by
    intro s t hst h1
    by_cases h : s = a ∨ t = a
    · refine ⟨false, fun h' => ?_, fun h' => ?_⟩
      · have h' : s = b := h'
        rcases h with h | h
        · exact hab (h.symm.trans h')
        · exact h1 (by rw [h', h, M.symmetric b a]; exact h0)
      · have h' : t = b := h'
        rcases h with h | h
        · exact h1 (by rw [h', h]; exact h0)
        · exact hab (h.symm.trans h')
    · rw [not_or] at h; exact ⟨true, h.1, h.2⟩
  let f : ArtinGroup M →* PushoutI φ := artinLift M (fun s => g (c s) s (hc s)) (by
    intro s t hst h1
    obtain ⟨i, hs, ht⟩ := hcommon s t hst h1
    have h2 := artin_braid (restrictMatrix M (side a b i)) (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)
      (fun e => hst (congrArg Subtype.val e)) h1
    have h3 := congrArg (of (φ := φ) i) h2
    rw [map_list_prod, map_list_prod, map_map, map_map, map_altWord, map_altWord] at h3
    rw [map_altWord, map_altWord, hg (c s) i s (hc s) hs, hg (c t) i t (hc t) ht]
    exact h3)
  -- the map back
  let r : PushoutI φ →* ArtinGroup M := lift (fun i => artinInclusion M (side a b i))
    (artinInclusion M ({a}ᶜ ∩ {b}ᶜ)) (fun i => PresentedGroup.ext fun s => by
      have h1 := congrArg (artinInclusion M (side a b i)) (artinMap_of M (inter_subset a b i) s)
      rw [artinInclusion_of] at h1
      rw [artinInclusion_of]
      exact h1)
  have hrf : r.comp f = MonoidHom.id _ := PresentedGroup.ext fun s => by
    show r (f (PresentedGroup.of s)) = PresentedGroup.of s
    rw [artinLift_of, lift_of, artinInclusion_of]
  exact ⟨f, Function.LeftInverse.injective (g := r) fun x => DFunLike.congr_fun hrf x⟩

end Split

/-- The Coxeter group of a set in a set. -/
lemma restrict_restrict_finite {B : Type u} (M : CoxeterMatrix B) (T : Set B) (S : Set T)
    [h : Finite (restrictMatrix M (Subtype.val '' S)).Group] :
    Finite (restrictMatrix (restrictMatrix M T) S).Group := by
  let cs := (restrictMatrix M (Subtype.val '' S)).toCoxeterSystem
  let cs' := (restrictMatrix (restrictMatrix M T) S).toCoxeterSystem
  have hx : ∀ x : (Subtype.val '' S : Set B), ∃ y : S, y.1.1 = x.1 := by
    rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  choose e he using hx
  have hM : ∀ i j, restrictMatrix (restrictMatrix M T) S (e i) (e j) =
      restrictMatrix M (Subtype.val '' S) i j := fun i j => by
    show M (e i).1.1 (e j).1.1 = M i.1 j.1
    rw [he, he]
  let f := cs.lift ⟨fun i => cs'.simple (e i), fun i j => by
    rw [← hM]; exact cs'.simple_mul_simple_pow _ _⟩
  refine Finite.of_surjective f fun w => ?_
  induction w using cs'.simple_induction_left with
  | one => exact ⟨1, map_one f⟩
  | mul_simple_left w s ih =>
    obtain ⟨v, rfl⟩ := ih
    refine ⟨cs.simple ⟨s.1.1, s.1, s.2, rfl⟩ * v, ?_⟩
    have h1 : f (cs.simple ⟨s.1.1, s.1, s.2, rfl⟩) = cs'.simple s :=
      (cs.lift_apply_simple _ _).trans (congrArg cs'.simple (Subtype.ext (Subtype.ext (he _))))
    exact (map_mul f _ _).trans (congrArg (· * f v) h1)

lemma IsTypeFC.restrict {B : Type u} {M : CoxeterMatrix B} (h : IsTypeFC M) (T : Set B) :
    IsTypeFC (restrictMatrix M T) := by
  intro S hS
  have := h (Subtype.val '' S) (by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact hS s hs t ht)
  exact restrict_restrict_finite M T S

instance {B : Type u} [Finite B] (M : CoxeterMatrix B) : Countable (ArtinGroup M) := by
  have : Countable (FreeGroup B) := Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
  exact Function.Surjective.countable (PresentedGroup.mk_surjective (artinRelators M))

/-- An amalgamated product of countable groups is countable. -/
lemma pushout_countable {G : Bool → Type u} {H : Type u} [∀ i, Group (G i)] [Group H]
    [∀ i, Countable (G i)] (φ : ∀ i, H →* G i) : Countable (PushoutI φ) := by
  let r : FreeGroup (Σ i, G i) →* PushoutI φ := FreeGroup.lift fun g => of g.1 g.2
  have hr : Function.Surjective r := fun x => by
    induction x using PushoutI.induction_on with
    | of i g => exact ⟨FreeGroup.of ⟨i, g⟩, FreeGroup.lift_apply_of⟩
    | base h =>
      exact ⟨FreeGroup.of ⟨true, φ true h⟩, FreeGroup.lift_apply_of.trans (of_apply_eq_base φ true h)⟩
    | mul x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x * y, map_mul _ _ _⟩
  have : Countable (FreeGroup (Σ i, G i)) :=
    Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
  exact hr.countable

/-- Artin groups of type FC have Property A and are exact. -/
theorem artin_typeFC (n : ℕ) : ∀ (B : Type u) [Finite B] (M : CoxeterMatrix B), Nat.card B = n →
    IsTypeFC M → GroupPropertyA (ArtinGroup M) ∧ ExactGroup.{u, w} (ArtinGroup M) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B _ M hB hM
  by_cases h : ∃ a b, a ≠ b ∧ M a b = 0
  · obtain ⟨a, b, hab, h0⟩ := h
    obtain ⟨f, hf⟩ := exists_embedding M a b hab h0
    have hside : ∀ i, GroupPropertyA (ArtinGroup (restrictMatrix M (side a b i))) := fun i => by
      refine (ih _ ?_ _ (restrictMatrix M (side a b i)) rfl (hM.restrict _)).1
      rw [← hB]
      cases i
      · exact Finite.card_subtype_lt (p := (· ∈ side a b false)) (x := b) (by simp [side])
      · exact Finite.card_subtype_lt (p := (· ∈ side a b true)) (x := a) (by simp [side])
    have hinj : ∀ i, Function.Injective (sideMap M a b i) := fun i => artinMap_injective M _
    have hc := pushout_countable (sideMap M a b)
    exact (amalgam_propertyA.{u, w} hinj hside).1.of_injective f hf
  · push Not at h
    have h1 : ∀ s t, M s t ≠ 0 := fun s t => by
      by_cases hst : s = t
      · subst hst; rw [M.diagonal]; exact one_ne_zero
      · exact h s t hst
    have h2 := hM Set.univ fun s _ t _ => h1 s t
    -- the whole Coxeter group is finite
    have : Finite M.Group := by
      let cs := (restrictMatrix M Set.univ).toCoxeterSystem
      let cs' := M.toCoxeterSystem
      let f := cs.lift ⟨fun i => cs'.simple i.1, fun i j => cs'.simple_mul_simple_pow i.1 j.1⟩
      refine Finite.of_surjective f fun w => ?_
      induction w using cs'.simple_induction_left with
      | one => exact ⟨1, map_one f⟩
      | mul_simple_left w s ih =>
        obtain ⟨v, rfl⟩ := ih
        exact ⟨cs.simple ⟨s, trivial⟩ * v, (map_mul f _ _).trans
          (congrArg (· * f v) (cs.lift_apply_simple _ _))⟩
    exact artin_exact_of_finite M

theorem corollary_3_5 : Corollary_3_5.{u, v, w} :=
  ⟨fun _ _ h => h.exactGroup, fun _ _ h => h.exactGroup, fun _ _ h => h.exactGroup,
    fun _ _ h => h.exactGroup, fun _ _ h => h.exactGroup,
    fun B _ M h => (artin_typeFC _ B M rfl h).2⟩

end PropA
