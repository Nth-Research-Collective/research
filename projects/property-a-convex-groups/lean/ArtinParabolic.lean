import Gates
import Challenge

/-!
# Parabolic subgroups of Artin groups embed

The Artin group of `T ⊆ B` embeds in the Artin group of `B`. The large group acts on pairs of a
shortest coset representative `d` of `W / W_T` and an element of the small group. (This is the
argument of Charney and Paris, "Convexity of parabolic subgroups in Artin groups".)
-/

open List CoxeterSystem

namespace PropA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma altWord_eq (s t : B) (m : ℕ) :
    altWord s t m = if Even m then alternatingWord s t m else alternatingWord t s m := by
  induction m generalizing s t with
  | zero => simp [altWord, alternatingWord]
  | succ m ih =>
    rw [altWord, ih, alternatingWord_succ', alternatingWord_succ']
    by_cases h : Even m <;> simp [h, Nat.even_add_one, -Nat.not_even_iff_odd]

/-- The two forms of the braid relations agree. -/
lemma altWord_rel_iff {N : Type*} [Monoid N] (f : B → N) (s t : B) (m : ℕ) :
    ((altWord s t m).map f).prod = ((altWord t s m).map f).prod ↔
      ((alternatingWord s t m).map f).prod = ((alternatingWord t s m).map f).prod := by
  rw [altWord_eq, altWord_eq]
  split_ifs
  · rfl
  · exact eq_comm

include cs in
lemma simple_injective : Function.Injective cs.simple := by
  intro i j h
  by_contra hne
  refine simple_mul_simple_pow_ne cs hne (n := 1) one_pos ?_ ?_
  · have := M.off_diagonal i j hne; omega
  · rw [pow_one, h, cs.simple_mul_simple_self]

variable {cs}

/-- Two shortest representatives of one coset agree. -/
lemma IsMin.unique {J : Set B} {d d' : W} (hd : IsMin cs J d) (hd' : IsMin cs J d') {ω ω' : List B}
    (hω : ∀ i ∈ ω, i ∈ J) (hω' : ∀ i ∈ ω', i ∈ J)
    (h : d * cs.wordProd ω = d' * cs.wordProd ω') : d = d' := by
  obtain ⟨ν, h1, h2, h3⟩ := exists_reduced_word cs J (ω' ++ ω.reverse) (by
    intro i hi
    rcases mem_append.1 hi with hi | hi
    exacts [hω' i hi, hω i (mem_reverse.1 hi)])
  rw [cs.wordProd_append, cs.wordProd_reverse] at h3
  have e : d = d' * cs.wordProd ν := by rw [h3, ← mul_assoc, ← h]; group
  have h4 := hd'.length_mul cs h2 h1
  rw [← e] at h4
  have h5 := hd ν.reverse fun i hi => h1 i (mem_reverse.1 hi)
  rw [cs.wordProd_reverse, e, mul_inv_cancel_right, ← e] at h5
  have : ν = [] := length_eq_zero_iff.1 (by omega)
  rw [e, this]; simp

/-- Deodhar's lemma: a generator moves a shortest representative to a shortest representative, or
fixes its coset. -/
lemma IsMin.step {J : Set B} {d : W} (hd : IsMin cs J d) (s : B)
    (h : ¬ IsMin cs J (cs.simple s * d)) : ∃ t ∈ J, cs.simple s * d = d * cs.simple t := by
  rw [isMin_iff] at h
  push Not at h
  obtain ⟨t, ht, h1⟩ := h
  refine ⟨t, ht, ?_⟩
  have h2 := (isMin_iff cs J d).1 hd t ht
  have h3 := (cs.length_mul_simple (cs.simple s * d) t).resolve_left h1
  have h4 := cs.length_simple_mul (d * cs.simple t) s
  have h5 := cs.length_simple_mul d s
  rw [← mul_assoc] at h4
  obtain ⟨δ, hδ, rfl⟩ := cs.exists_isReduced d
  have h6 : cs.length (cs.simple s * cs.wordProd δ) = cs.length (cs.wordProd δ) + 1 := by omega
  rw [← cs.wordProd_cons] at h3 h6 ⊢
  obtain ⟨j, hj, e⟩ := exchange cs (s :: δ) (cs.isReflection_simple t) (by omega)
  rcases j with _ | j
  · rw [eraseIdx_cons_zero] at e
    rw [← e, cs.simple_mul_simple_cancel_right]
  · exfalso
    rw [eraseIdx_cons_succ, cs.wordProd_cons, cs.wordProd_cons, mul_assoc, mul_right_inj] at e
    rw [e] at h2
    have h7 := cs.length_wordProd_le (δ.eraseIdx j)
    have h8 := length_eraseIdx_le δ j
    rw [hδ.eq] at h2
    omega

section Action

variable {N : Type*} [Group N] (J : Set B) (f : B → N)

/-- Pairs of a shortest representative and an element of `N`. -/
abbrev CosetPair (cs : CoxeterSystem M W) (J : Set B) (N : Type*) : Type _ := {d : W // IsMin cs J d} × N

open scoped Classical in
/-- The action of the generator `s`, with a sign. -/
noncomputable def cosetStep (e : ℤ) (s : B) (p : CosetPair cs J N) : CosetPair cs J N :=
  if h : IsMin cs J (cs.simple s * p.1.1) then (⟨_, h⟩, p.2)
  else (p.1, f (p.1.2.step s h).choose ^ e * p.2)

lemma cosetStep_pos (e : ℤ) (s : B) (p : CosetPair cs J N) (h : IsMin cs J (cs.simple s * p.1.1)) :
    cosetStep J f e s p = (⟨_, h⟩, p.2) := dite_eq_left h

lemma cosetStep_neg (e : ℤ) (s : B) (p : CosetPair cs J N)
    (h : ¬ IsMin cs J (cs.simple s * p.1.1)) :
    cosetStep J f e s p = (p.1, f (p.1.2.step s h).choose ^ e * p.2) := dite_eq_right h

lemma cosetStep_cancel (e : ℤ) (s : B) (p : CosetPair cs J N) :
    cosetStep J f e s (cosetStep J f (-e) s p) = p := by
  obtain ⟨⟨d, hd⟩, a⟩ := p
  by_cases h : IsMin cs J (cs.simple s * d)
  · have h' : IsMin cs J (cs.simple s * (cs.simple s * d)) := by
      rwa [cs.simple_mul_simple_cancel_left]
    rw [cosetStep_pos J f (-e) s _ h, cosetStep_pos J f e s _ h']
    exact Prod.ext (Subtype.ext (cs.simple_mul_simple_cancel_left s)) rfl
  · rw [cosetStep_neg J f (-e) s _ h, cosetStep_neg J f e s _ h]
    exact Prod.ext rfl (by simp)

/-- The generator `s` as a permutation. -/
noncomputable def cosetPerm (s : B) : Equiv.Perm (CosetPair cs J N) where
  toFun := cosetStep J f 1 s
  invFun := cosetStep J f (-1) s
  left_inv p := by simpa using cosetStep_cancel J f (-1) s p
  right_inv p := cosetStep_cancel J f 1 s p

/-- A reduced word acts by a reduced word in `J`. -/
lemma coset_word (ω : List B) (hω : cs.IsReduced ω) (d : {d : W // IsMin cs J d}) (a : N) :
    ∃ (d' : {d : W // IsMin cs J d}) (τ : List B), (∀ i ∈ τ, i ∈ J) ∧ cs.IsReduced τ ∧
      cs.wordProd ω * d.1 = d'.1 * cs.wordProd τ ∧
      ((ω.map (cosetPerm (cs := cs) J f)).prod) (d, a) = (d', (τ.map f).prod * a) := by
  induction ω with
  | nil => exact ⟨d, [], by simp, by simp [CoxeterSystem.IsReduced], by simp, by simp⟩
  | cons s ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    obtain ⟨d', τ, h1, h2, h3, h4⟩ := ih hω'
    rw [map_cons, prod_cons, Equiv.Perm.mul_apply, h4]
    show ∃ d'' τ', _ ∧ _ ∧ _ ∧ cosetStep J f 1 s _ = _
    by_cases h : IsMin cs J (cs.simple s * d'.1)
    · refine ⟨⟨_, h⟩, τ, h1, h2, ?_, ?_⟩
      · rw [cs.wordProd_cons, mul_assoc, h3, mul_assoc]
      · simp [cosetStep, h]
    · have hs := (d'.2.step s h).choose_spec
      set t := (d'.2.step s h).choose with ht
      refine ⟨d', t :: τ, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases mem_cons.1 hi with rfl | hi
        exacts [hs.1, h1 i hi]
      · -- the new word is reduced
        rw [CoxeterSystem.IsReduced, cs.wordProd_cons, length_cons]
        rcases cs.length_simple_mul (cs.wordProd τ) t with h5 | h5
        · rw [h5, h2.eq]
        exfalso
        have hx : cs.simple s * (cs.wordProd ω * d.1) = d'.1 * (cs.simple t * cs.wordProd τ) := by
          rw [h3, ← mul_assoc, hs.2, mul_assoc]
        obtain ⟨τ', t1, t2, t3⟩ := exists_reduced_word cs J (t :: τ) (by
          intro i hi
          rcases mem_cons.1 hi with rfl | hi
          exacts [hs.1, h1 i hi])
        rw [cs.wordProd_cons] at t3
        have l1 := d'.2.length_mul cs h2 h1
        have l2 := d'.2.length_mul cs t2 t1
        rw [t3, ← hx] at l2
        rw [← h3] at l1
        have l3 : τ'.length + 1 = τ.length := by rw [← t2.eq, t3, ← h2.eq]; exact h5
        obtain ⟨δ, hδ, e⟩ := cs.exists_isReduced d.1
        rw [e, ← cs.wordProd_append] at l1 l2
        obtain ⟨j, hj, e2⟩ := exchange_left cs (ω ++ δ) (cs.isReflection_simple s) (by omega)
        rcases lt_or_ge j ω.length with hj' | hj'
        · rw [eraseIdx_append_of_lt_length hj', cs.wordProd_append, cs.wordProd_append, ← mul_assoc,
            mul_left_inj, ← cs.wordProd_cons] at e2
          have := hω.eq
          rw [e2] at this
          have h7 := cs.length_wordProd_le (ω.eraseIdx j)
          have h8 := length_eraseIdx_le ω j
          simp at this; omega
        · rw [eraseIdx_append_of_length_le hj', cs.wordProd_append, cs.wordProd_append, ← e, hx]
            at e2
          have e3 : cs.wordProd (δ.eraseIdx (j - ω.length)) =
              d.1 * cs.wordProd (τ.reverse ++ [t] ++ τ) := by
            have a1 : cs.wordProd ω = d'.1 * cs.wordProd τ * d.1⁻¹ := by
              rw [← h3, mul_inv_cancel_right]
            rw [a1] at e2
            rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_reverse, cs.wordProd_singleton]
            have := congrArg (fun x => (d'.1 * cs.wordProd τ * d.1⁻¹)⁻¹ * x) e2
            simp only [inv_mul_cancel_left] at this
            rw [← this]; group
          have h7 := d.2 (τ.reverse ++ [t] ++ τ) (by
            intro i hi
            simp only [mem_append, mem_singleton, mem_reverse, or_assoc] at hi
            rcases hi with hi | rfl | hi
            exacts [h1 i hi, hs.1, h1 i hi])
          rw [← e3, e, hδ.eq] at h7
          have h8 := cs.length_wordProd_le (δ.eraseIdx (j - ω.length))
          rw [length_append] at hj
          rw [length_eraseIdx_of_lt (by omega)] at h8
          omega
      · rw [cs.wordProd_cons, cs.wordProd_cons, mul_assoc, h3, ← mul_assoc, hs.2, mul_assoc]
      · simp [cosetStep, h, ← ht, mul_assoc]

/-- The action satisfies the braid relations. -/
lemma coset_braid (hf : ∀ s ∈ J, ∀ t ∈ J, s ≠ t → M s t ≠ 0 →
      ((alternatingWord s t (M s t)).map f).prod = ((alternatingWord t s (M s t)).map f).prod)
    {s t : B} (hst : s ≠ t) :
    ((alternatingWord s t (M s t)).map (cosetPerm (cs := cs) J f)).prod =
      ((alternatingWord t s (M s t)).map (cosetPerm (cs := cs) J f)).prod := by
  ext1 ⟨d, a⟩
  have r1 := isReduced_alternating cs hst (Or.inr le_rfl : M s t = 0 ∨ M s t ≤ M s t)
  have r2 := isReduced_alternating cs hst.symm
    (Or.inr (M.symmetric s t).le : M t s = 0 ∨ M s t ≤ M t s)
  obtain ⟨d₁, τ₁, a1, a2, a3, a4⟩ := coset_word J f _ r1 d a
  obtain ⟨d₂, τ₂, b1, b2, b3, b4⟩ := coset_word J f _ r2 d a
  have h : cs.wordProd (alternatingWord s t (M s t)) = cs.wordProd (alternatingWord t s (M s t)) := by
    have := cs.wordProd_braidWord_eq s t
    rwa [braidWord, braidWord, M.symmetric t s] at this
  rw [h, b3] at a3
  have hd := b2 |> fun _ => IsMin.unique d₂.2 d₁.2 b1 a1 a3
  rw [hd, mul_right_inj] at a3
  rw [a4, b4, matsumoto J f hf _ τ₁ τ₂ rfl a1 b1 a2 b2 a3.symm, Subtype.ext hd]

/-- The Artin group acts on the pairs. -/
noncomputable def cosetHom (hf : ∀ s ∈ J, ∀ t ∈ J, s ≠ t → M s t ≠ 0 →
      ((alternatingWord s t (M s t)).map f).prod = ((alternatingWord t s (M s t)).map f).prod) :
    ArtinGroup M →* Equiv.Perm (CosetPair cs J N) :=
  PresentedGroup.toGroup (f := cosetPerm J f) (by
    rintro _ ⟨s, t, hst, h0, rfl⟩
    rw [map_mul, map_inv, map_list_prod, map_list_prod, map_map, map_map, mul_inv_eq_one]
    have : ⇑(FreeGroup.lift (cosetPerm (cs := cs) J f)) ∘ FreeGroup.of = cosetPerm J f := by
      ext1 i; simp
    rw [this]
    exact (altWord_rel_iff _ s t _).2 (coset_braid J f hf hst))

lemma cosetHom_one (hf) {t : B} (ht : t ∈ J) (h1 : IsMin cs J 1) (a : N) :
    cosetHom (cs := cs) J f hf (PresentedGroup.of t) (⟨1, h1⟩, a) = (⟨1, h1⟩, f t * a) := by
  rw [cosetHom, PresentedGroup.toGroup.of]
  show cosetStep J f 1 t _ = _
  have h : ¬ IsMin cs J (cs.simple t * 1) := by
    rw [isMin_iff]
    intro h
    have := h t ht
    simp at this
  have hs := (h1.step t h).choose_spec
  have : (h1.step t h).choose = t :=
    simple_injective cs ((one_mul _).symm.trans (hs.2.symm.trans (mul_one _)))
  rw [cosetStep_neg J f 1 t _ h]
  simp only [this, zpow_one]

end Action

section Inclusion

variable (M) (T : Set B)

/-- The relations of the Artin group of `T` hold in the Artin group of `B`. -/
def artinInclusion : ArtinGroup (restrictMatrix M T) →* ArtinGroup M :=
  PresentedGroup.toGroup (f := fun t => PresentedGroup.of t.1) (by
    rintro _ ⟨s, t, hst, h0, rfl⟩
    rw [map_mul, map_inv, map_list_prod, map_list_prod, map_map, map_map, mul_inv_eq_one]
    have h1 : ⇑(FreeGroup.lift fun t : T => (PresentedGroup.of t.1 : ArtinGroup M)) ∘
        FreeGroup.of = fun t : T => PresentedGroup.of t.1 := by ext1 i; simp
    rw [h1]
    have h2 : PresentedGroup.mk (artinRelators M)
        (((altWord s.1 t.1 (M s t)).map FreeGroup.of).prod *
          ((altWord t.1 s.1 (M s t)).map FreeGroup.of).prod⁻¹) = 1 :=
      PresentedGroup.one_of_mem ⟨s.1, t.1, fun h => hst (Subtype.ext h), h0, rfl⟩
    rw [map_mul, map_inv, map_list_prod, map_list_prod, map_map, map_map, mul_inv_eq_one] at h2
    have h3 : ∀ (s t : T) (m : ℕ), (altWord s t m).map (fun t : T =>
        (PresentedGroup.of t.1 : ArtinGroup M)) =
          (altWord s.1 t.1 m).map (⇑(PresentedGroup.mk (artinRelators M)) ∘ FreeGroup.of) := by
      intro s t m
      induction m generalizing s t with
      | zero => rfl
      | succ m ih => rw [altWord, altWord, map_cons, map_cons, ih]; rfl
    rw [h3, h3]
    exact h2)

@[simp] lemma artinInclusion_of (t : T) :
    artinInclusion M T (PresentedGroup.of t) = PresentedGroup.of t.1 := PresentedGroup.toGroup.of _

/-- The braid relations hold in an Artin group. -/
lemma artin_braid {s t : B} (hst : s ≠ t) (h0 : M s t ≠ 0) :
    ((altWord s t (M s t)).map (PresentedGroup.of : B → ArtinGroup M)).prod =
      ((altWord t s (M s t)).map (PresentedGroup.of : B → ArtinGroup M)).prod := by
  have h2 : PresentedGroup.mk (artinRelators M)
      (((altWord s t (M s t)).map FreeGroup.of).prod *
        ((altWord t s (M s t)).map FreeGroup.of).prod⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨s, t, hst, h0, rfl⟩
  rw [map_mul, map_inv, map_list_prod, map_list_prod, map_map, map_map, mul_inv_eq_one] at h2
  exact h2

/-- Parabolic subgroups of an Artin group embed. -/
theorem artinInclusion_injective : Function.Injective (artinInclusion M T) := by
  classical
  let cs := M.toCoxeterSystem
  let f : B → ArtinGroup (restrictMatrix M T) := fun i =>
    if h : i ∈ T then PresentedGroup.of ⟨i, h⟩ else 1
  have hword : ∀ (s t : B) (hs : s ∈ T) (ht : t ∈ T) (m : ℕ), (altWord s t m).map f =
      (altWord (⟨s, hs⟩ : T) ⟨t, ht⟩ m).map PresentedGroup.of := by
    intro s t hs ht m
    induction m generalizing s t with
    | zero => rfl
    | succ m ih => rw [altWord, altWord, map_cons, map_cons, ih t s ht hs]; simp [f, hs]
  have hf : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → M s t ≠ 0 →
      ((alternatingWord s t (M s t)).map f).prod = ((alternatingWord t s (M s t)).map f).prod := by
    intro s hs t ht hst h0
    rw [← altWord_rel_iff, hword s t hs ht, hword t s ht hs]
    exact artin_braid (restrictMatrix M T) (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)
      (fun h => hst (congrArg Subtype.val h)) h0
  have h1 : IsMin cs T 1 := fun ω _ => by simp
  have key : ∀ x a, cosetHom (cs := cs) T f hf (artinInclusion M T x) (⟨1, h1⟩, a) =
      (⟨1, h1⟩, x * a) := by
    intro x
    induction x using PresentedGroup.induction_on with
    | H z =>
      induction z using FreeGroup.induction_on with
      | one => intro a; simp
      | of t =>
        intro a
        show cosetHom T f hf (artinInclusion M T (PresentedGroup.of t)) _ = (_, PresentedGroup.of t * a)
        rw [artinInclusion_of, cosetHom_one T f hf t.2 h1]
        simp [f]
      | inv_of t ih =>
        intro a
        rw [map_inv, map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ih, mul_inv_cancel_left]
      | mul x y hx hy =>
        intro a
        rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
  intro x y hxy
  have h2 := key x 1
  rw [hxy, key y 1] at h2
  simpa using (Prod.mk.inj h2).2.symm

end Inclusion

end PropA
