import GarsideLattice
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Weak Garside groups of finite type are exact
-/

open Set CategoryTheory

universe u v w

namespace PropA

namespace GarsideStructure

variable {C : Type v} [Category.{v} C] (S : GarsideStructure C)

include S in
lemma cancel_left {x y z : C} (a : x ⟶ y) {f g : y ⟶ z} (h : a ≫ f = a ≫ g) : f = g :=
  S.cancel a f g (𝟙 _) (by simpa using h)

include S in
lemma cancel_right {x y z : C} (b : y ⟶ z) {f g : x ⟶ y} (h : f ≫ b = g ≫ b) : f = g :=
  S.cancel (𝟙 _) f g b (by simpa using h)

include S in
lemma leftFractions : (⊤ : MorphismProperty C).HasLeftCalculusOfFractions where
  exists_leftFraction X Y φ := by
    obtain ⟨-, ⟨j, m⟩, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := S.lattice_from _ ⟨_, φ.f⟩ ⟨_, φ.s⟩
    exact ⟨⟨b, a, trivial⟩, ha.trans hb.symm⟩
  ext X' X Y f₁ f₂ s _ h := ⟨Y, 𝟙 _, trivial, by rw [S.cancel_left s h]⟩

include S in
lemma rightFractions : (⊤ : MorphismProperty C).HasRightCalculusOfFractions where
  exists_rightFraction X Y φ := by
    obtain ⟨-, ⟨j, m⟩, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := S.lattice_to _ ⟨_, φ.f⟩ ⟨_, φ.s⟩
    exact ⟨⟨a, trivial, b⟩, ha.trans hb.symm⟩
  ext X Y Y' f₁ f₂ s _ h := ⟨X, 𝟙 _, trivial, by rw [S.cancel_right s h]⟩

include S in
/-- The category embeds in its enveloping groupoid. -/
lemma homMk_injective {x y : C} {f g : x ⟶ y} (h : FreeGroupoid.homMk f = FreeGroupoid.homMk g) :
    f = g := by
  have := S.leftFractions
  obtain ⟨Z, s, -, hs⟩ :=
    (MorphismProperty.map_eq_iff_postcomp (FreeGroupoid.of C) (⊤ : MorphismProperty C) f g).1 h
  exact S.cancel_right s hs

include S in
lemma exists_left {x y : C} (f : FreeGroupoid.mk x ⟶ FreeGroupoid.mk y) :
    ∃ (z : C) (a : x ⟶ z) (s : y ⟶ z), f ≫ FreeGroupoid.homMk s = FreeGroupoid.homMk a := by
  have := S.leftFractions
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (FreeGroupoid.of C) (⊤ : MorphismProperty C) f
  refine ⟨_, φ.f, φ.s, ?_⟩
  rw [hφ]
  exact φ.map_comp_map_s _ _

include S in
lemma exists_right {x y : C} (f : FreeGroupoid.mk x ⟶ FreeGroupoid.mk y) :
    ∃ (z : C) (s : z ⟶ x) (a : z ⟶ y), FreeGroupoid.homMk s ≫ f = FreeGroupoid.homMk a := by
  have := S.rightFractions
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction (FreeGroupoid.of C) (⊤ : MorphismProperty C) f
  refine ⟨_, φ.s, φ.f, ?_⟩
  rw [hφ]
  exact φ.map_s_comp_map _ _

lemma φ_full {x y : C} (k : S.φ.obj x ⟶ S.φ.obj y) : ∃ h : x ⟶ y, S.φ.map h = k := by
  let e : C ≌ C := CategoryTheory.Equivalence.mk S.φ S.ψ (eqToIso S.φ_ψ.symm) (eqToIso S.ψ_φ)
  have : S.φ.IsEquivalence := e.isEquivalence_functor
  exact S.φ.map_surjective k

lemma φ_surj (y : C) : ∃ x, y = S.φ.obj x :=
  ⟨S.ψ.obj y, (Functor.congr_obj S.ψ_φ y).symm⟩

/-- The morphisms of the enveloping groupoid from `x`. -/
abbrev From (x : C) : Type v := Σ y : C, (FreeGroupoid.mk x ⟶ FreeGroupoid.mk y)

variable {x : C}

/-- Left divisibility. -/
def Le (f g : From x) : Prop := ∃ h : f.1 ⟶ g.1, f.2 ≫ FreeGroupoid.homMk h = g.2

/-- Multiplication by `Δ`. -/
def shift (f : From x) : From x := ⟨S.φ.obj f.1, f.2 ≫ FreeGroupoid.homMk (S.Δ.app f.1)⟩

lemma homMk_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    FreeGroupoid.homMk (f ≫ g) = FreeGroupoid.homMk f ≫ FreeGroupoid.homMk g :=
  (FreeGroupoid.of C).map_comp f g

lemma homMk_id (a : C) : FreeGroupoid.homMk (𝟙 a) = 𝟙 (FreeGroupoid.mk a) :=
  (FreeGroupoid.of C).map_id a

lemma le_trans' {f g h : From x} (h1 : Le f g) (h2 : Le g h) : Le f h := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a ≫ b, by rw [homMk_comp, ← Category.assoc, ha, hb]⟩

lemma naturality {y z : C} (h : y ⟶ z) : h ≫ S.Δ.app z = S.Δ.app y ≫ S.φ.map h :=
  S.Δ.naturality h

lemma le_mk {y z : C} {u : FreeGroupoid.mk x ⟶ FreeGroupoid.mk y}
    {v : FreeGroupoid.mk x ⟶ FreeGroupoid.mk z} :
    Le ⟨y, u⟩ ⟨z, v⟩ ↔ ∃ h : y ⟶ z, u ≫ FreeGroupoid.homMk h = v := Iff.rfl

lemma shift_mk {y : C} (u : FreeGroupoid.mk x ⟶ FreeGroupoid.mk y) :
    S.shift ⟨y, u⟩ = ⟨S.φ.obj y, u ≫ FreeGroupoid.homMk (S.Δ.app y)⟩ := rfl

lemma shift_mono : ∀ {f g : From x}, Le f g → Le (S.shift f) (S.shift g) := by
  rintro ⟨y, u⟩ ⟨z, v⟩ h
  obtain ⟨k, rfl⟩ := le_mk.1 h
  rw [shift_mk, shift_mk, le_mk]
  exact ⟨S.φ.map k, by rw [Category.assoc, ← homMk_comp, ← S.naturality, homMk_comp,
    ← Category.assoc]⟩

lemma shift_mono' : ∀ {f g : From x}, Le (S.shift f) (S.shift g) → Le f g := by
  rintro ⟨y, u⟩ ⟨z, v⟩ h
  rw [shift_mk, shift_mk, le_mk] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨h, rfl⟩ := S.φ_full k
  rw [Category.assoc, ← homMk_comp, ← S.naturality, homMk_comp, ← Category.assoc,
    cancel_mono] at hk
  exact ⟨h, hk⟩

/-- Each morphism of `C` divides a power of `Δ`. -/
lemma exists_shift (n : ℕ) : ∀ {y z : C} (s : y ⟶ z), S.len s ≤ n →
    ∃ m : ℕ, ∀ p : FreeGroupoid.mk x ⟶ FreeGroupoid.mk y,
      Le ⟨z, p ≫ FreeGroupoid.homMk s⟩ (S.shift^[m] ⟨y, p⟩) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y z s hs
  by_cases h0 : S.len s = 0
  · obtain ⟨rfl, rfl⟩ := (S.len_eq_zero s).1 h0
    exact ⟨0, fun p => ⟨𝟙 _, by simp⟩⟩
  by_cases hat : ∀ (t : C) (g : y ⟶ t) (h : t ⟶ z), s = g ≫ h → S.len g = 0 ∨ S.len h = 0
  · obtain ⟨s', hs'⟩ := S.atom_simple s h0 hat
    refine ⟨1, fun p => ?_⟩
    rw [Function.iterate_one, shift_mk, le_mk]
    exact ⟨s', by rw [Category.assoc, ← homMk_comp, hs']⟩
  · push Not at hat
    obtain ⟨t, g, h, rfl, hg, hh⟩ := hat
    rw [S.len_comp] at hs
    obtain ⟨m₁, h₁⟩ := ih (S.len g) (by omega) g le_rfl
    obtain ⟨m₂, h₂⟩ := ih (S.len h) (by omega) h le_rfl
    refine ⟨m₂ + m₁, fun p => ?_⟩
    have e : p ≫ FreeGroupoid.homMk (g ≫ h) =
        (p ≫ FreeGroupoid.homMk g) ≫ FreeGroupoid.homMk h := by
      rw [homMk_comp, Category.assoc]
    rw [e, Function.iterate_add_apply]
    refine le_trans' (h₂ _) ?_
    have mono : ∀ (m : ℕ) {f g : From x}, Le f g → Le (S.shift^[m] f) (S.shift^[m] g) := by
      intro m
      induction m with
      | zero => exact id
      | succ m ihm =>
        intro f g hfg
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact S.shift_mono (ihm hfg)
    exact mono m₂ (h₁ p)

/-- The shift lattice of a Garside structure of finite type. -/
noncomputable def shiftLattice (hS : S.FiniteType) (x : C) : ShiftLattice (From x) where
  le := Le
  refl f := ⟨𝟙 _, by rw [homMk_id, Category.comp_id]⟩
  trans := le_trans'
  antisymm := by
    rintro ⟨y, u⟩ ⟨z, v⟩ ⟨h, hh⟩ ⟨k, hk⟩
    change y ⟶ z at h
    change z ⟶ y at k
    change u ≫ _ = v at hh
    change v ≫ _ = u at hk
    have e : FreeGroupoid.homMk (h ≫ k) = FreeGroupoid.homMk (𝟙 y) := by
      rw [homMk_id, ← cancel_epi u, homMk_comp, ← Category.assoc, hh, hk, Category.comp_id]
    have e1 := congrArg S.len (S.homMk_injective e)
    have e2 : S.len (𝟙 y) = 0 := (S.len_eq_zero _).2 ⟨rfl, rfl⟩
    rw [S.len_comp, e2] at e1
    obtain ⟨rfl, rfl⟩ := (S.len_eq_zero h).1 (by omega)
    rw [← hh, eqToHom_refl, homMk_id, Category.comp_id]
  join := by
    rintro ⟨y, u⟩ ⟨z, v⟩
    obtain ⟨w, s, b, hsb⟩ := S.exists_right (inv u ≫ v)
    obtain ⟨-, ⟨t, j⟩, ⟨h₁, e₁⟩, ⟨h₂, e₂⟩, hj⟩ := S.lattice_from w ⟨y, s⟩ ⟨z, b⟩
    change y ⟶ t at h₁
    change z ⟶ t at h₂
    change s ≫ h₁ = j at e₁
    change b ≫ h₂ = j at e₂
    have key : u ≫ inv (FreeGroupoid.homMk s) = v ≫ inv (FreeGroupoid.homMk b) := by
      rw [← hsb]
      simp
    refine ⟨⟨t, u ≫ FreeGroupoid.homMk h₁⟩, ⟨h₁, rfl⟩, ⟨h₂, ?_⟩, ?_⟩
    · show v ≫ _ = u ≫ _
      have a1 : u ≫ FreeGroupoid.homMk h₁ =
          (u ≫ inv (FreeGroupoid.homMk s)) ≫ FreeGroupoid.homMk (s ≫ h₁) := by
        rw [homMk_comp]; simp
      rw [a1, e₁, key, ← e₂, homMk_comp]
      simp
    · rintro ⟨q, r⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
      change y ⟶ q at k₁
      change z ⟶ q at k₂
      change u ≫ _ = r at hk₁
      change v ≫ _ = r at hk₂
      have a1 : s ≫ k₁ = b ≫ k₂ := by
        apply S.homMk_injective
        have : v = u ≫ inv (FreeGroupoid.homMk s) ≫ FreeGroupoid.homMk b := by
          rw [← hsb]; simp
        rw [this, ← hk₁, Category.assoc, cancel_epi, Category.assoc, IsIso.inv_comp_eq] at hk₂
        rw [homMk_comp, homMk_comp, hk₂]
      obtain ⟨m, hm⟩ := hj ⟨q, s ≫ k₁⟩ ⟨k₁, rfl⟩ ⟨k₂, a1.symm⟩
      change t ⟶ q at m
      change j ≫ m = s ≫ k₁ at hm
      refine ⟨m, ?_⟩
      show (u ≫ _) ≫ _ = r
      rw [← e₁, Category.assoc] at hm
      rw [Category.assoc, ← homMk_comp, S.cancel_left s hm, hk₁]
  D := S.shift
  mono := S.shift_mono
  mono' := S.shift_mono'
  surj := by
    rintro ⟨y, u⟩
    obtain ⟨z, rfl⟩ := S.φ_surj y
    exact ⟨⟨z, u ≫ inv (FreeGroupoid.homMk (S.Δ.app z))⟩, by simp [shift]⟩
  le_D f := ⟨S.Δ.app f.1, rfl⟩
  conn := by
    rintro ⟨y, u⟩ ⟨z, v⟩
    obtain ⟨w, a, s, has⟩ := S.exists_left (inv u ≫ v)
    obtain ⟨m, hm⟩ := S.exists_shift (x := x) _ s le_rfl
    refine ⟨m, le_trans' ⟨a, ?_⟩ (hm v)⟩
    show u ≫ _ = v ≫ _
    rw [← has]; simp
  fin_one := by
    classical
    have : Finite _ := hS
    let T := {f : Σ x y : C, (x ⟶ y) // ∃ f' : f.2.1 ⟶ S.φ.obj f.1, f.2.2 ≫ f' = S.Δ.app f.1}
    refine ⟨Nat.card T, fun f => ?_⟩
    obtain ⟨y, u⟩ := f
    let F : T → From x := fun s => if h : s.1.1 = y then
      ⟨s.1.2.1, u ≫ FreeGroupoid.homMk (eqToHom h.symm ≫ s.1.2.2)⟩ else ⟨y, u⟩
    have hsub : {g : From x | Le ⟨y, u⟩ g ∧ Le g (S.shift ⟨y, u⟩)} ⊆ F '' univ := by
      rintro ⟨z, v⟩ ⟨h1, h2⟩
      obtain ⟨h, hh⟩ := le_mk.1 h1
      rw [shift_mk, le_mk] at h2
      obtain ⟨k, hk⟩ := h2
      have e : h ≫ k = S.Δ.app y := by
        apply S.homMk_injective
        rw [← hh, Category.assoc, cancel_epi] at hk
        rw [homMk_comp, hk]
      refine ⟨⟨⟨y, z, h⟩, k, e⟩, trivial, ?_⟩
      simp [F, hh]
    refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
    rw [encard_univ, ENat.card_eq_coe_natCard]

end GarsideStructure

/-- A group that embeds in an isotropy group of the enveloping groupoid has Property A and is
exact. -/
theorem GarsideStructure.exactGroup {C : Type v} [Category.{v} C] (S : GarsideStructure C)
    (hS : S.FiniteType) {x : C} {G : Type u} [Group G]
    (e : G →* (FreeGroupoid.mk x ⟶ FreeGroupoid.mk x)) (he : Function.Injective e) :
    GroupPropertyA G ∧ ExactGroup.{u, w} G := by
  let _ : MulAction G (GarsideStructure.From x) :=
    { smul := fun g f => ⟨f.1, e g ≫ f.2⟩
      one_smul := fun f => by
        show (⟨f.1, e 1 ≫ f.2⟩ : GarsideStructure.From x) = f
        rw [map_one]
        show (⟨f.1, 𝟙 _ ≫ f.2⟩ : GarsideStructure.From x) = f
        rw [Category.id_comp]
      mul_smul := fun g h f => by
        show (⟨f.1, e (g * h) ≫ f.2⟩ : GarsideStructure.From x) = ⟨f.1, e g ≫ e h ≫ f.2⟩
        rw [map_mul, ← Category.assoc]
        rfl }
  have : Nonempty (GarsideStructure.From x) := ⟨⟨x, 𝟙 _⟩⟩
  refine (S.shiftLattice hS x).exactGroup ?_ ?_ ?_
  · rintro g p q ⟨h, hh⟩
    refine ⟨h, ?_⟩
    show (e g ≫ p.2) ≫ _ = e g ≫ q.2
    rw [Category.assoc, hh]
  · rintro g ⟨y, u⟩
    show (⟨S.φ.obj y, (e g ≫ u) ≫ FreeGroupoid.homMk (S.Δ.app y)⟩ : GarsideStructure.From x) =
      ⟨S.φ.obj y, e g ≫ u ≫ FreeGroupoid.homMk (S.Δ.app y)⟩
    rw [Category.assoc]
  · rintro g ⟨y, u⟩ h
    have h1 : e g ≫ u = u := eq_of_heq (Sigma.mk.inj h).2
    have h2 : e g = 𝟙 _ := by rw [← cancel_mono u, h1, Category.id_comp]
    exact he (h2.trans (map_one e).symm)

theorem IsWeakGarsideGroupOfFiniteType.exactGroup {G : Type u} [Group G]
    (h : IsWeakGarsideGroupOfFiniteType.{u, v} G) : ExactGroup.{u, w} G := by
  obtain ⟨C, _, S, hS, x, ⟨e⟩⟩ := h
  exact (S.exactGroup hS e.toMonoidHom e.injective).2

end PropA
