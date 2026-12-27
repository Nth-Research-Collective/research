import ArtinMonoid
import Garside

/-!
# Artin groups of finite Coxeter groups are exact

If `W` is finite, then the lift `Δ` of its longest element gives a Garside structure on the Artin
monoid, seen as a category with one object.
-/

open List CoxeterSystem CategoryTheory

universe u w

namespace PropA

namespace ArtinMonoid

variable {B : Type u} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

section Finite

variable [Finite W]

include cs in
lemma exists_longest : ∃ g : W, ∀ z, Pre cs z g := by
  have hfin : (Set.range cs.length).Finite := Set.finite_range _
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have h0 : ∀ s t, s ≠ t → M s t ≠ 0 := fun s t hst h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_of_finite (cs.simple s * cs.simple t))
    exact simple_mul_simple_pow_ne cs hst hn (Or.inl h) h1
  obtain ⟨g, -, h⟩ := exists_greatest (cs := cs) (fun _ => True) trivial (fun _ _ _ _ => trivial) N
    (fun w _ => hN ⟨w, rfl⟩) (fun z s t hst _ _ _ _ => ⟨h0 s t hst, trivial⟩)
  exact ⟨g, fun z => h z trivial⟩

/-- The longest element. -/
noncomputable def longest : W := (exists_longest cs).choose

lemma pre_longest (z : W) : Pre cs z (longest cs) := (exists_longest cs).choose_spec z

lemma eq_longest {z : W} (h : cs.length (longest cs) ≤ cs.length z) : z = longest cs := by
  have h1 := pre_longest cs z
  have : z⁻¹ * longest cs = 1 := cs.length_eq_zero_iff.1 (by rw [Pre] at h1; omega)
  exact inv_mul_eq_one.1 this

/-- The Garside element. -/
noncomputable def garsideElt : ArtinMonoid M := sec cs (longest cs)

lemma sec_dvd (w : W) : sec cs w ∣ garsideElt cs := ⟨_, (sec_pre (pre_longest cs w)).symm⟩

lemma of_dvd (s : B) : of s ∣ garsideElt cs := by rw [← sec_simple cs]; exact sec_dvd cs _

/-- Conjugation by the Garside element permutes the generators. -/
lemma exists_conj (s : B) : ∃ t, of s * garsideElt cs = garsideElt cs * of t := by
  set g := longest cs with hg
  have h1 := pre_longest cs (cs.simple s)
  rw [← hg] at h1
  set r := (cs.simple s)⁻¹ * g with hr
  have h2 : cs.length g = cs.length r + 1 := by
    rw [Pre, cs.length_simple, ← hr] at h1; omega
  obtain ⟨t, h3, h4⟩ := (pre_longest cs r).exists_step (fun e => by rw [e, ← hg] at h2; omega)
  have h5 : r * cs.simple t = g := eq_longest cs (by rw [h3, ← hg, h2])
  have e1 : garsideElt cs = of s * sec cs r := by
    rw [← sec_simple cs, garsideElt, ← sec_pre h1]
  have e2 : garsideElt cs = sec cs r * of t := by
    rw [← sec_simple cs, garsideElt, ← sec_mul (adds_simple_iff.2 h3), h5]
  refine ⟨t, ?_⟩
  nth_rewrite 1 [e2]
  rw [← mul_assoc, ← e1]

lemma exists_conj' (t : B) : ∃ s, garsideElt cs * of t = of s * garsideElt cs := by
  set g := longest cs with hg
  have h1 : cs.length (g * cs.simple t) + 1 = cs.length g := by
    refine (cs.length_mul_simple g t).resolve_left fun h => ?_
    have := (pre_longest cs (g * cs.simple t)).length_le
    rw [← hg] at this; omega
  set r := g * cs.simple t with hr
  -- `r` has a left ascent
  have h2 := pre_longest cs r⁻¹
  rw [← hg] at h2
  obtain ⟨s, h3, h4⟩ := h2.exists_step (fun e => by rw [← e, cs.length_inv] at h1; omega)
  have h5 : cs.length (cs.simple s * r) = cs.length r + 1 := by
    rw [← cs.length_inv, mul_inv_rev, cs.inv_simple, h3, cs.length_inv]
  have h6 : cs.simple s * r = g := eq_longest cs (by rw [h5, ← hg, h1])
  have h7 : r * cs.simple t = g := by rw [hr, cs.simple_mul_simple_cancel_right]
  have e1 : garsideElt cs = of s * sec cs r := by
    rw [← sec_simple cs, garsideElt, ← sec_mul (by rw [Adds, h5, cs.length_simple, add_comm]), h6]
  have e2 : garsideElt cs = sec cs r * of t := by
    rw [← sec_simple cs, garsideElt, ← sec_mul (by rw [Adds, h7, cs.length_simple, h1]), h7]
  refine ⟨s, ?_⟩
  nth_rewrite 2 [e2]
  rw [← mul_assoc, ← e1]

lemma exists_φ (q : ArtinMonoid M) : ∃ r, q * garsideElt cs = garsideElt cs * r := by
  induction q using induction with
  | one => exact ⟨1, by simp⟩
  | mul s q ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨t, ht⟩ := exists_conj cs s
    exact ⟨of t * r, by rw [mul_assoc, hr, ← mul_assoc, ht, mul_assoc]⟩

lemma exists_ψ (q : ArtinMonoid M) : ∃ r, garsideElt cs * q = r * garsideElt cs := by
  induction q using induction with
  | one => exact ⟨1, by simp⟩
  | mul s q ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨t, ht⟩ := exists_conj' cs s
    exact ⟨of t * r, by rw [← mul_assoc, ht, mul_assoc, hr, mul_assoc]⟩

/-- Conjugation by the Garside element. -/
noncomputable def conjHom : ArtinMonoid M →* ArtinMonoid M where
  toFun q := (exists_φ cs q).choose
  map_one' := cancel_left (a := garsideElt cs) (by rw [← (exists_φ cs 1).choose_spec]; simp)
  map_mul' p q := cancel_left (a := garsideElt cs) (by
    rw [← (exists_φ cs (p * q)).choose_spec, ← mul_assoc, ← (exists_φ cs p).choose_spec, mul_assoc,
      mul_assoc, ← (exists_φ cs q).choose_spec])

lemma conjHom_spec (q : ArtinMonoid M) : q * garsideElt cs = garsideElt cs * conjHom cs q :=
  (exists_φ cs q).choose_spec

/-- The inverse conjugation. -/
noncomputable def conjInv : ArtinMonoid M →* ArtinMonoid M where
  toFun q := (exists_ψ cs q).choose
  map_one' := cancel_right (a := garsideElt cs) (by rw [← (exists_ψ cs 1).choose_spec]; simp)
  map_mul' p q := cancel_right (a := garsideElt cs) (by
    rw [← (exists_ψ cs (p * q)).choose_spec, mul_assoc, ← (exists_ψ cs q).choose_spec, ← mul_assoc,
      ← mul_assoc, ← (exists_ψ cs p).choose_spec])

lemma conjInv_spec (q : ArtinMonoid M) : garsideElt cs * q = conjInv cs q * garsideElt cs :=
  (exists_ψ cs q).choose_spec

lemma conjInv_conjHom (q : ArtinMonoid M) : conjInv cs (conjHom cs q) = q :=
  cancel_right (a := garsideElt cs) (by rw [← conjInv_spec, ← conjHom_spec])

lemma conjHom_conjInv (q : ArtinMonoid M) : conjHom cs (conjInv cs q) = q :=
  cancel_left (a := garsideElt cs) (by rw [← conjHom_spec, ← conjInv_spec])

/-- Each element divides a power of the Garside element. -/
lemma dvd_pow (q : ArtinMonoid M) : ∃ n, q ∣ garsideElt cs ^ n := by
  induction q using induction with
  | one => exact ⟨0, one_dvd _⟩
  | mul s q ih =>
    obtain ⟨n, r, hr⟩ := ih
    have key : ∀ (n : ℕ) (s : B), ∃ t, of s * garsideElt cs ^ n = garsideElt cs ^ n * of t := by
      intro n
      induction n with
      | zero => intro s; exact ⟨s, by simp⟩
      | succ n ih =>
        intro s
        obtain ⟨t, ht⟩ := ih s
        obtain ⟨t', ht'⟩ := exists_conj cs t
        exact ⟨t', by rw [pow_succ, ← mul_assoc, ht, mul_assoc, ht', ← mul_assoc]⟩
    obtain ⟨t, ht⟩ := key n s
    refine ⟨n + 1, (Dvd.intro r ?_).trans (b := garsideElt cs ^ n * of t) ?_⟩
    · rw [mul_assoc, ← hr, ht]
    · rw [pow_succ]; exact mul_dvd_mul_left _ (of_dvd cs t)

include cs in
lemma common_multiple (p q : ArtinMonoid M) : ∃ r, p ∣ r ∧ q ∣ r := by
  obtain ⟨m, hm⟩ := dvd_pow cs p
  obtain ⟨n, hn⟩ := dvd_pow cs q
  exact ⟨garsideElt cs ^ (m + n), hm.trans (pow_dvd_pow _ (by omega)),
    hn.trans (pow_dvd_pow _ (by omega))⟩

lemma finite_divisors : {q : ArtinMonoid M | q ∣ garsideElt cs}.Finite := by
  refine (Set.finite_range (sec cs)).subset ?_
  rintro q ⟨r, hr⟩
  exact ⟨proj cs q, (eq_sec_of_mul cs hr.symm).symm⟩

end Finite

/-! ### The category with one object -/

/-- The object of a monoid, seen as a category. -/
inductive Pt (N : Type u) : Type u
  | pt

instance (N : Type u) [Monoid N] : Category.{u} (Pt N) where
  Hom _ _ := N
  id _ := (1 : N)
  comp f g := (f * g : N)
  id_comp := one_mul (M := N)
  comp_id := mul_one (M := N)
  assoc := mul_assoc (G := N)

instance (N : Type u) [Group N] : Groupoid.{u} (Pt N) where
  inv f := (f⁻¹ : N)
  inv_comp := inv_mul_cancel (G := N)
  comp_inv := mul_inv_cancel (G := N)

/-- A homomorphism as a functor. -/
def functorOf {N N' : Type u} [Monoid N] [Monoid N'] (f : N →* N') : Pt N ⥤ Pt N' where
  obj _ := .pt
  map q := (f q : N')
  map_id _ := map_one f
  map_comp := map_mul f

/-- The Garside structure of the Artin monoid of a finite Coxeter group. -/
noncomputable def garside [Finite W] : GarsideStructure (Pt (ArtinMonoid M)) where
  φ := functorOf (conjHom cs)
  ψ := functorOf (conjInv cs)
  φ_ψ := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ q => by
    exact (conjInv_conjHom cs q).trans ((one_mul _).trans (mul_one (M := ArtinMonoid M) q)).symm)
  ψ_φ := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ q => by
    exact (conjHom_conjInv cs q).trans ((one_mul _).trans (mul_one (M := ArtinMonoid M) q)).symm)
  Δ := { app := fun _ => garsideElt cs, naturality := fun _ _ q => conjHom_spec cs q }
  len q := len (M := M) q
  len_comp p q := len_mul (M := M) p q
  len_eq_zero := by
    rintro ⟨⟩ ⟨⟩ q
    exact (len_eq_zero (M := M)).trans ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩
  cancel a f g b h := cancel_right (M := M) (a := b) (cancel_left (M := M) (a := a) h)
  atom_simple := by
    intro x y q h0 h
    rcases eq_one_or (M := M) q with rfl | ⟨s, r, rfl⟩
    · exact (h0 len_one).elim
    · have h1 := (h .pt (of s) r rfl).resolve_left (by
        have := len_of (M := M) s
        omega)
      have h2 : r = 1 := (len_eq_zero (M := M)).1 h1
      subst h2
      obtain ⟨r, hr⟩ := of_dvd cs s
      refine ⟨r, ?_⟩
      show (of s * 1) * r = garsideElt cs
      rw [mul_one, hr]
  lattice_from := by
    rintro x ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    have dv : ∀ p q : ArtinMonoid M, p ∣ q ↔ ∃ h : ArtinMonoid M, p * h = q :=
      fun p q => ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩
    constructor
    · obtain ⟨d, h1, h2, h3⟩ := exists_gcd (M := M) a b
      refine ⟨⟨.pt, d⟩, (dv d a).1 h1, (dv d b).1 h2, ?_⟩
      rintro ⟨⟨⟩, c⟩ h4 h5
      exact (dv c d).1 (h3 c ((dv c a).2 h4) ((dv c b).2 h5))
    · obtain ⟨r, r1, r2⟩ := common_multiple cs a b
      obtain ⟨d, h1, h2, h3⟩ := exists_lcm (M := M) _ a b r le_rfl r1 r2
      refine ⟨⟨.pt, d⟩, (dv a d).1 h1, (dv b d).1 h2, ?_⟩
      rintro ⟨⟨⟩, c⟩ h4 h5
      exact (dv d c).1 (h3 c ((dv a c).2 h4) ((dv b c).2 h5))
  lattice_to := by
    rintro x ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    -- the reversal changes the sides
    let R : ArtinMonoid M → ArtinMonoid M := fun q => (rev q).unop
    have hR : ∀ q, R (R q) = q := rev_rev
    have hRm : ∀ p q, R (p * q) = R q * R p := fun p q => by simp [R]
    have dv : ∀ p q : ArtinMonoid M, R p ∣ R q ↔ ∃ h : ArtinMonoid M, h * p = q := fun p q => by
      constructor
      · rintro ⟨r, h⟩
        exact ⟨R r, by rw [← hR q, h, hRm, hR]⟩
      · rintro ⟨h, rfl⟩
        exact ⟨R h, hRm h p⟩
    constructor
    · obtain ⟨d, h1, h2, h3⟩ := exists_gcd (R a) (R b)
      rw [← hR d] at h1 h2 h3
      refine ⟨⟨.pt, R d⟩, (dv _ a).1 h1, (dv _ b).1 h2, ?_⟩
      rintro ⟨⟨⟩, c⟩ h4 h5
      exact (dv c _).1 (h3 _ ((dv c a).2 h4) ((dv c b).2 h5))
    · obtain ⟨r, r1, r2⟩ := common_multiple cs (R a) (R b)
      obtain ⟨d, h1, h2, h3⟩ := exists_lcm _ (R a) (R b) r le_rfl r1 r2
      rw [← hR d] at h1 h2 h3
      refine ⟨⟨.pt, R d⟩, (dv a _).1 h1, (dv b _).1 h2, ?_⟩
      rintro ⟨⟨⟩, c⟩ h4 h5
      exact (dv _ c).1 (h3 _ ((dv a c).2 h4) ((dv b c).2 h5))

lemma garside_finiteType [Finite W] : (garside cs).FiniteType := by
  have := (finite_divisors cs).to_subtype
  let F : {q : ArtinMonoid M | q ∣ garsideElt cs} →
      Σ x y : Pt (ArtinMonoid M), (x ⟶ y) := fun q => ⟨.pt, .pt, q.1⟩
  refine ((Set.finite_range F).subset ?_).to_subtype
  rintro ⟨⟨⟩, ⟨⟩, q⟩ ⟨r, hr⟩
  exact ⟨⟨q, r, hr.symm⟩, rfl⟩

end ArtinMonoid

open ArtinMonoid

/-- The Artin group of a finite Coxeter group has Property A and is exact. -/
theorem artin_exact_of_finite {B : Type u} (M : CoxeterMatrix B) [Finite M.Group] :
    GroupPropertyA (ArtinGroup M) ∧ ExactGroup.{u, w} (ArtinGroup M) := by
  let cs := M.toCoxeterSystem
  let x : Pt (ArtinMonoid M) := .pt
  -- the Artin group maps to the enveloping groupoid
  let ι : ArtinMonoid M →* (FreeGroupoid.mk x ⟶ FreeGroupoid.mk x) :=
    { toFun := fun q => FreeGroupoid.homMk (show x ⟶ x from q)
      map_one' := (FreeGroupoid.of (Pt (ArtinMonoid M))).map_id x
      map_mul' := fun p q => (FreeGroupoid.of (Pt (ArtinMonoid M))).map_comp
        (show x ⟶ x from p) (show x ⟶ x from q) }
  let ρ : ArtinGroup M →* (FreeGroupoid.mk x ⟶ FreeGroupoid.mk x) :=
    PresentedGroup.toGroup (f := fun s => ι (ArtinMonoid.of s)) (by
      rintro _ ⟨s, t, hst, h0, rfl⟩
      rw [map_mul, map_inv, map_list_prod, map_list_prod, map_map, map_map, mul_inv_eq_one]
      have h1 : ⇑(FreeGroup.lift fun s => ι (ArtinMonoid.of s)) ∘ FreeGroup.of =
          ι ∘ ArtinMonoid.of := by ext1 i; simp
      rw [h1, ← map_map, ← map_map, ← map_list_prod, ← map_list_prod, ArtinMonoid.braid hst h0])
  -- and back
  let κ : ArtinMonoid M →* ArtinGroup M := ArtinMonoid.lift PresentedGroup.of fun s t hst h0 =>
    artin_braid M hst h0
  let L : FreeGroupoid (Pt (ArtinMonoid M)) ⥤ Pt (ArtinGroup M) := FreeGroupoid.lift (functorOf κ)
  let l : (FreeGroupoid.mk x ⟶ FreeGroupoid.mk x) →* ArtinGroup M :=
    { toFun := fun f => L.map f
      map_one' := L.map_id _
      map_mul' := fun f g => L.map_comp f g }
  have h : l.comp ρ = MonoidHom.id _ := by
    refine PresentedGroup.ext fun s => ?_
    show L.map (ρ (PresentedGroup.of s)) = PresentedGroup.of s
    have h1 : ρ (PresentedGroup.of s) = ι (ArtinMonoid.of s) := PresentedGroup.toGroup.of _
    rw [h1]
    have h2 : L.map (ι (ArtinMonoid.of s)) = (functorOf κ).map (X := x) (Y := x) (ArtinMonoid.of s) :=
      FreeGroupoid.lift_map_homMk (functorOf κ) _
    have h3 : κ (ArtinMonoid.of s) = PresentedGroup.of s := ArtinMonoid.lift_of _ _ s
    exact h2.trans h3
  refine (garside cs).exactGroup (garside_finiteType cs) ρ ?_
  exact Function.LeftInverse.injective (g := l) fun a => DFunLike.congr_fun h a

end PropA
