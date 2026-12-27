import ArtinParabolic
import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# The Artin monoid

Normal forms in the Artin monoid (Michel, "A note on words in braid monoids"): the monoid acts on
pairs `(c, y)` with `c : W`, and this gives for each `q` the greatest `w : W` whose lift divides `q`.
This gives cancellation, and least common multiples for elements with a common multiple.
-/

open List CoxeterSystem

namespace PropA

variable {B : Type*} (M : CoxeterMatrix B)

/-- The braid relations. -/
def braidRel (a b : FreeMonoid B) : Prop := ∃ s t, s ≠ t ∧ M s t ≠ 0 ∧
  a = FreeMonoid.ofList (altWord s t (M s t)) ∧ b = FreeMonoid.ofList (altWord t s (M s t))

/-- The Artin monoid. -/
abbrev ArtinMonoid : Type _ := PresentedMonoid (braidRel M)

namespace ArtinMonoid

variable {M}

/-- The generators. -/
def of (s : B) : ArtinMonoid M := PresentedMonoid.of (braidRel M) s

/-- The universal property, with the relations as alternating words. -/
def lift {N : Type*} [Monoid N] (f : B → N) (hf : ∀ s t, s ≠ t → M s t ≠ 0 →
    ((altWord s t (M s t)).map f).prod = ((altWord t s (M s t)).map f).prod) : ArtinMonoid M →* N :=
  PresentedMonoid.lift f (by
    rintro _ _ ⟨s, t, hst, h0, rfl, rfl⟩
    rw [FreeMonoid.lift_ofList, FreeMonoid.lift_ofList]
    exact hf s t hst h0)

@[simp] lemma lift_of {N : Type*} [Monoid N] (f : B → N) (hf) (s : B) :
    lift (M := M) f hf (of s) = f s := by
  simp [lift, of]

lemma braid {s t : B} (hst : s ≠ t) (h0 : M s t ≠ 0) :
    ((altWord s t (M s t)).map (of : B → ArtinMonoid M)).prod =
      ((altWord t s (M s t)).map (of : B → ArtinMonoid M)).prod := by
  have h : PresentedMonoid.mk (braidRel M) _ = PresentedMonoid.mk (braidRel M) _ :=
    (Con.eq _).2 (ConGen.Rel.of _ _ ⟨s, t, hst, h0, rfl, rfl⟩)
  have key : ∀ l : List B, (l.map (of : B → ArtinMonoid M)).prod =
      PresentedMonoid.mk (braidRel M) (FreeMonoid.ofList l) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [map_cons, prod_cons, ih, FreeMonoid.ofList_cons, map_mul]; rfl
  rw [key, key]
  exact h

@[elab_as_elim]
lemma induction {p : ArtinMonoid M → Prop} (q : ArtinMonoid M) (one : p 1)
    (mul : ∀ s q, p q → p (of s * q)) : p q := by
  have h : Submonoid.closure (Set.range (PresentedMonoid.of (braidRel M))) = ⊤ :=
    PresentedMonoid.closure_range_of _
  have hq : q ∈ Submonoid.closure (Set.range (PresentedMonoid.of (braidRel M))) := by rw [h]; trivial
  induction hq using Submonoid.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih => obtain ⟨s, rfl⟩ := hx; exact mul s y ih

/-- The length homomorphism. -/
def lenHom : ArtinMonoid M →* Multiplicative ℕ := lift (fun _ => Multiplicative.ofAdd 1) (by
  have : ∀ (s t : B) m, ((altWord s t m).map fun _ => Multiplicative.ofAdd (1 : ℕ)).prod =
      Multiplicative.ofAdd m := fun s t m => by
    induction m generalizing s t with
    | zero => rfl
    | succ m ih => rw [altWord, map_cons, prod_cons, ih, ← ofAdd_add, add_comm]
  intro s t _ _
  rw [this, this])

/-- The length of an element. -/
def len (q : ArtinMonoid M) : ℕ := (lenHom q).toAdd

@[simp] lemma len_one : len (1 : ArtinMonoid M) = 0 := by simp [len]
@[simp] lemma len_mul (p q : ArtinMonoid M) : len (p * q) = len p + len q := by simp [len]
@[simp] lemma len_of (s : B) : len (of s : ArtinMonoid M) = 1 := by simp [len, lenHom]

lemma eq_one_or (q : ArtinMonoid M) : q = 1 ∨ ∃ s r, q = of s * r := by
  induction q using induction with
  | one => exact Or.inl rfl
  | mul s q _ => exact Or.inr ⟨s, q, rfl⟩

lemma len_eq_zero {q : ArtinMonoid M} : len q = 0 ↔ q = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, len_one]⟩
  rcases eq_one_or q with h1 | ⟨s, r, rfl⟩
  · exact h1
  · simp at h

section Lift

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The lift of an element of `W` to the monoid. -/
noncomputable def sec (w : W) : ArtinMonoid M := ((cs.exists_isReduced w).choose.map of).prod

lemma sec_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    sec cs (cs.wordProd ω) = (ω.map (of : B → ArtinMonoid M)).prod := by
  obtain ⟨h1, h2⟩ := (cs.exists_isReduced (cs.wordProd ω)).choose_spec
  exact matsumoto Set.univ of (fun s _ t _ hst h0 => (altWord_rel_iff _ s t _).1 (braid hst h0)) _ _ _
    rfl (by simp) (by simp) h1 hω h2.symm

lemma sec_one : sec cs (1 : W) = 1 := by
  have := sec_wordProd cs (ω := []) (by simp [CoxeterSystem.IsReduced])
  simpa using this

lemma sec_simple (s : B) : sec cs (cs.simple s) = of s := by
  have := sec_wordProd cs (ω := [s]) (by simp [CoxeterSystem.IsReduced])
  simpa using this

variable {cs}

lemma sec_mul {u v : W} (h : Adds cs u v) : sec cs (u * v) = sec cs u * sec cs v := by
  obtain ⟨ω, h1, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ν, h2, rfl⟩ := cs.exists_isReduced v
  rw [Adds, h1.eq, h2.eq, ← cs.wordProd_append] at h
  rw [← cs.wordProd_append, sec_wordProd cs (ω := ω ++ ν) (by
    rw [CoxeterSystem.IsReduced, h, length_append]), sec_wordProd cs h1, sec_wordProd cs h2,
    map_append, prod_append]

lemma sec_pre {u w : W} (h : Pre cs u w) : sec cs u * sec cs (u⁻¹ * w) = sec cs w := by
  rw [← sec_mul h.adds, mul_inv_cancel_left]

variable (cs)

lemma len_sec (w : W) : len (sec cs w) = cs.length w := by
  obtain ⟨ω, h1, rfl⟩ := cs.exists_isReduced w
  rw [sec_wordProd cs h1, h1.eq]
  clear h1
  induction ω with
  | nil => simp
  | cons s ω ih => rw [map_cons, prod_cons, len_mul, ih, len_of, length_cons, add_comm]

/-- The projection to the Coxeter group. -/
noncomputable def proj : ArtinMonoid M →* W := lift cs.simple (by
  intro s t _ _
  rw [altWord_rel_iff]
  have := cs.wordProd_braidWord_eq s t
  rwa [braidWord, braidWord, M.symmetric t s] at this)

lemma proj_of (s : B) : proj cs (of s) = cs.simple s := lift_of _ _ _

lemma length_proj_le (q : ArtinMonoid M) : cs.length (proj cs q) ≤ len q := by
  induction q using induction with
  | one => simp
  | mul s q ih =>
    rw [map_mul, len_mul, len_of, proj_of]
    have := cs.length_mul_le (cs.simple s) (proj cs q)
    rw [cs.length_simple] at this; omega

lemma eq_sec {q : ArtinMonoid M} (h : cs.length (proj cs q) = len q) : q = sec cs (proj cs q) := by
  induction q using induction with
  | one => simp [sec_one]
  | mul s q ih =>
    rw [map_mul, len_mul, len_of, proj_of] at h
    have h1 := cs.length_mul_le (cs.simple s) (proj cs q)
    have h2 := length_proj_le cs q
    rw [cs.length_simple] at h1
    rw [map_mul, proj_of, sec_mul (by rw [Adds, cs.length_simple]; omega), sec_simple,
      ← ih (by omega)]

lemma proj_sec (w : W) : proj cs (sec cs w) = w := by
  obtain ⟨ω, h1, rfl⟩ := cs.exists_isReduced w
  rw [sec_wordProd cs h1]
  clear h1
  induction ω with
  | nil => simp
  | cons s ω ih => rw [map_cons, prod_cons, map_mul, ih, proj_of, cs.wordProd_cons]

/-- The divisors of a lift are lifts. -/
lemma eq_sec_of_mul {p r : ArtinMonoid M} {w : W} (h : p * r = sec cs w) :
    p = sec cs (proj cs p) := by
  refine eq_sec cs ?_
  have h1 := congrArg len h
  have h2 := congrArg (proj cs) h
  rw [len_mul, len_sec] at h1
  rw [proj_sec, map_mul] at h2
  have h3 := length_proj_le cs p
  have h4 := length_proj_le cs r
  have h5 := cs.length_mul_le (proj cs p) (proj cs r)
  rw [h2] at h5
  omega

/-- The gate of `c` for `u`. -/
noncomputable def gate (u c : W) : W := (exists_gate (cs := cs) u c).choose

lemma gate_pre (u c : W) : Pre cs (gate cs u c) c := (exists_gate u c).choose_spec.1.1
lemma gate_adds (u c : W) : Adds cs u (gate cs u c) := (exists_gate u c).choose_spec.1.2
lemma gate_max {u c z : W} (h1 : Pre cs z c) (h2 : Adds cs u z) : Pre cs z (gate cs u c) :=
  (exists_gate u c).choose_spec.2 z h1 h2

/-- The action of `u : W` on the pairs. -/
noncomputable def act (u : W) : Function.End (W × ArtinMonoid M) := fun p =>
  (u * gate cs u p.1, sec cs ((gate cs u p.1)⁻¹ * p.1) * p.2)

lemma act_one : act cs 1 = 1 := by
  funext ⟨c, y⟩
  have h : gate cs 1 c = c := (gate_pre cs 1 c).antisymm (gate_max cs (.refl cs c) (by simp [Adds]))
  show ((1 : W) * gate cs 1 c, sec cs ((gate cs 1 c)⁻¹ * c) * y) = (c, y)
  rw [h, one_mul, inv_mul_cancel, sec_one, one_mul]

variable {cs} in
lemma Adds.assoc_right {u v z : W} (h1 : Adds cs u v) (h2 : Adds cs (u * v) z) :
    Adds cs v z ∧ Adds cs u (v * z) := by
  rw [Adds] at *
  have h3 := cs.length_mul_le u (v * z)
  have h4 := cs.length_mul_le v z
  rw [← mul_assoc] at h3
  refine ⟨by omega, ?_⟩
  rw [Adds, ← mul_assoc]; omega

lemma act_mul {u v : W} (h : Adds cs u v) : act cs (u * v) = act cs u * act cs v := by
  funext ⟨c, y⟩
  show ((u * v) * gate cs (u * v) c, sec cs ((gate cs (u * v) c)⁻¹ * c) * y) =
    (u * gate cs u (v * gate cs v c), sec cs ((gate cs u (v * gate cs v c))⁻¹ * (v * gate cs v c)) *
      (sec cs ((gate cs v c)⁻¹ * c) * y))
  set z := gate cs (u * v) c
  set zv := gate cs v c
  obtain ⟨a1, a2⟩ := Adds.assoc_right h (gate_adds cs (u * v) c)
  have hzv : Pre cs z zv := gate_max cs (gate_pre cs _ c) a1
  have key : gate cs u (v * zv) = v * z := by
    set z' := gate cs u (v * zv) with hz'
    have b1 : Pre cs (v * z) z' := gate_max cs (hzv.mul_left (gate_adds cs v c)) a2
    have b2 : Pre cs v z' := (Pre.of_adds cs a1).trans b1
    have b3 : Pre cs z' (v * zv) := gate_pre cs _ _
    have b4 : Pre cs (v⁻¹ * z') zv := by
      refine Pre.of_mul_left (u := v) ?_ b2.adds (gate_adds cs v c)
      rwa [mul_inv_cancel_left]
    have b5 : Adds cs (u * v) (v⁻¹ * z') := by
      have c1 := gate_adds cs u (v * zv)
      have c2 := b2.adds
      rw [Adds] at *
      rw [show u * v * (v⁻¹ * z') = u * z' by group]
      rw [mul_inv_cancel_left] at c2
      rw [← hz'] at c1
      omega
    have b6 : Pre cs (v⁻¹ * z') z := gate_max cs (b4.trans (gate_pre cs v c)) b5
    have b7 := b6.mul_left a1
    rw [mul_inv_cancel_left] at b7
    exact b7.antisymm b1
  rw [key]
  refine Prod.ext (mul_assoc _ _ _) ?_
  show _ = _ * (_ * y)
  rw [← mul_assoc, show (v * z)⁻¹ * (v * zv) = z⁻¹ * zv by group]
  have hc := gate_pre cs v c
  have : Adds cs (z⁻¹ * zv) (zv⁻¹ * c) := by
    have := (hzv.inv_mul hc).adds
    rwa [show (z⁻¹ * zv)⁻¹ * (z⁻¹ * c) = zv⁻¹ * c by group] at this
  rw [← sec_mul this]
  group

lemma act_word {ω : List B} (hω : cs.IsReduced ω) :
    (ω.map fun s => act cs (cs.simple s)).prod = act cs (cs.wordProd ω) := by
  induction ω with
  | nil => simp [act_one]
  | cons s ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    rw [map_cons, prod_cons, ih hω', cs.wordProd_cons, act_mul]
    rw [Adds, ← cs.wordProd_cons, hω.eq, hω'.eq, cs.length_simple, length_cons, add_comm]

/-- The action of the monoid on the pairs. -/
noncomputable def actHom : ArtinMonoid M →* Function.End (W × ArtinMonoid M) :=
  lift (fun s => act cs (cs.simple s)) (by
    intro s t hst h0
    rw [altWord_rel_iff, act_word cs (isReduced_alternating cs hst (Or.inr le_rfl)),
      act_word cs (isReduced_alternating cs hst.symm (Or.inr (M.symmetric s t).le))]
    have := cs.wordProd_braidWord_eq s t
    rw [braidWord, braidWord, M.symmetric t s] at this
    rw [this])

lemma actHom_sec (w : W) : actHom cs (sec cs w) = act cs w := by
  obtain ⟨ω, h1, rfl⟩ := cs.exists_isReduced w
  rw [sec_wordProd cs h1, ← act_word cs h1, map_list_prod, map_map]
  rfl

lemma act_value (u : W) (p : W × ArtinMonoid M) :
    sec cs (act cs u p).1 * (act cs u p).2 = sec cs u * (sec cs p.1 * p.2) := by
  show sec cs (u * gate cs u p.1) * (sec cs ((gate cs u p.1)⁻¹ * p.1) * p.2) = _
  rw [sec_mul (gate_adds cs u p.1), mul_assoc, ← mul_assoc (sec cs (gate cs u p.1)),
    sec_pre (gate_pre cs u p.1)]

lemma actHom_value (q : ArtinMonoid M) (p : W × ArtinMonoid M) :
    sec cs (actHom cs q p).1 * (actHom cs q p).2 = q * (sec cs p.1 * p.2) := by
  induction q using induction with
  | one => rw [map_one, end_one_apply, one_mul]
  | mul s q ih =>
    rw [map_mul]
    show sec cs (actHom cs (of s) (actHom cs q p)).1 * (actHom cs (of s) (actHom cs q p)).2 = _
    rw [← sec_simple cs, actHom_sec, act_value, ih, mul_assoc]

/-- The greatest element of `W` whose lift divides `q`. -/
noncomputable def head (q : ArtinMonoid M) : W := (actHom cs q (1, 1)).1

/-- The rest of `q`. -/
noncomputable def tail (q : ArtinMonoid M) : ArtinMonoid M := (actHom cs q (1, 1)).2

lemma head_mul_tail (q : ArtinMonoid M) : sec cs (head cs q) * tail cs q = q := by
  have := actHom_value cs q (1, 1)
  rwa [sec_one, one_mul, mul_one] at this

lemma act_head (u : W) (q : ArtinMonoid M) : head cs (sec cs u * q) = u * gate cs u (head cs q) ∧
    tail cs (sec cs u * q) = sec cs ((gate cs u (head cs q))⁻¹ * head cs q) * tail cs q := by
  have : actHom cs (sec cs u * q) (1, 1) = act cs u (actHom cs q (1, 1)) := by
    rw [map_mul, actHom_sec]; rfl
  rw [head, tail, this]
  exact ⟨rfl, rfl⟩

lemma pre_head {w : W} {q : ArtinMonoid M} : Pre cs w (head cs q) ↔ sec cs w ∣ q := by
  constructor
  · intro h
    refine ⟨sec cs (w⁻¹ * head cs q) * tail cs q, ?_⟩
    rw [← mul_assoc, sec_pre h, head_mul_tail]
  · rintro ⟨r, rfl⟩
    rw [(act_head cs w r).1]
    exact Pre.of_adds cs (gate_adds cs _ _)

end Lift

/-! ### Cancellation and least common multiples -/

lemma of_cancel {s : B} {p q : ArtinMonoid M} (h : of s * p = of s * q) : p = q := by
  let cs := M.toCoxeterSystem
  rw [← sec_simple cs] at h
  obtain ⟨a1, a2⟩ := act_head cs (cs.simple s) p
  obtain ⟨b1, b2⟩ := act_head cs (cs.simple s) q
  rw [h, b1, mul_right_inj] at a1
  rw [h, b2] at a2
  have hp := gate_pre cs (cs.simple s) (head cs p)
  have hq := gate_pre cs (cs.simple s) (head cs q)
  rw [← head_mul_tail cs p, ← head_mul_tail cs q, ← sec_pre hp, ← sec_pre hq, mul_assoc, mul_assoc,
    ← a2, a1]

lemma cancel_left {a p q : ArtinMonoid M} (h : a * p = a * q) : p = q := by
  induction a using induction with
  | one => simpa using h
  | mul s a ih => rw [mul_assoc, mul_assoc] at h; exact ih (of_cancel h)

/-- The reversal. -/
def rev : ArtinMonoid M →* (ArtinMonoid M)ᵐᵒᵖ := lift (fun s => MulOpposite.op (of s)) (by
  intro s t hst h0
  have key : ∀ l : List B, (l.map fun s => MulOpposite.op (of s : ArtinMonoid M)).prod =
      MulOpposite.op ((l.reverse.map of).prod) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [map_cons, prod_cons, ih, reverse_cons, map_append, prod_append, ← MulOpposite.op_mul]
      simp
  have hr : ∀ (s t : B) m, (alternatingWord s t m).reverse = altWord t s m := by
    intro s t m
    induction m generalizing s t with
    | zero => rfl
    | succ m ih => rw [alternatingWord_succ, concat_eq_append, reverse_append, ih]; rfl
  rw [altWord_rel_iff, key, key, hr, hr, braid hst h0])

lemma rev_rev (q : ArtinMonoid M) : (rev (rev q).unop).unop = q := by
  induction q using induction with
  | one => simp
  | mul s q ih =>
    rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ih]
    simp [rev]

lemma cancel_right {a p q : ArtinMonoid M} (h : p * a = q * a) : p = q := by
  have h1 := congrArg (fun x => (rev x).unop) h
  simp only [map_mul, MulOpposite.unop_mul] at h1
  have := cancel_left h1
  rw [← rev_rev p, this, rev_rev]

/-- The lift of the longest element of the dihedral group of `s` and `t`. -/
noncomputable def braidOf (s t : B) : ArtinMonoid M :=
  sec M.toCoxeterSystem (braidElt M.toCoxeterSystem s t)

lemma braidOf_dvd {s t : B} (hst : s ≠ t) {q : ArtinMonoid M} (hs : of s ∣ q) (ht : of t ∣ q) :
    M s t ≠ 0 ∧ braidOf s t ∣ q := by
  let cs := M.toCoxeterSystem
  rw [← sec_simple cs, ← pre_head] at hs ht
  obtain ⟨h0, h⟩ := braid_pre hst hs ht
  exact ⟨h0, (pre_head cs).1 h⟩

lemma of_dvd_braidOf {s t : B} (hst : s ≠ t) (h0 : M s t ≠ 0) :
    of s ∣ (braidOf s t : ArtinMonoid M) ∧ of t ∣ (braidOf s t : ArtinMonoid M) := by
  let cs := M.toCoxeterSystem
  obtain ⟨h1, h2⟩ := simple_pre_braid (cs := cs) hst h0
  exact ⟨⟨_, by rw [← sec_simple cs]; exact (sec_pre h1).symm⟩,
    ⟨_, by rw [← sec_simple cs]; exact (sec_pre h2).symm⟩⟩

lemma mul_dvd_mul_left_iff' {a p q : ArtinMonoid M} : a * p ∣ a * q ↔ p ∣ q := by
  constructor
  · rintro ⟨r, h⟩; exact ⟨r, cancel_left (by rw [h, mul_assoc])⟩
  · rintro ⟨r, rfl⟩; exact ⟨r, by rw [mul_assoc]⟩

lemma len_le_of_dvd {p q : ArtinMonoid M} (h : p ∣ q) : len p ≤ len q := by
  obtain ⟨r, rfl⟩ := h; simp

/-- Two elements with a common multiple have a least common multiple. -/
theorem exists_lcm (n : ℕ) : ∀ a b q : ArtinMonoid M, len q ≤ n → a ∣ q → b ∣ q →
    ∃ j, a ∣ j ∧ b ∣ j ∧ ∀ r, a ∣ r → b ∣ r → j ∣ r := by
  induction n with
  | zero =>
    intro a b q hq ha hb
    have h1 := len_le_of_dvd ha; have h2 := len_le_of_dvd hb
    rw [len_eq_zero.1 (by omega : len a = 0), len_eq_zero.1 (by omega : len b = 0)]
    exact ⟨1, dvd_rfl, dvd_rfl, fun r h _ => h⟩
  | succ n ih =>
    intro a b q hq ha hb
    rcases eq_one_or a with rfl | ⟨s, a', rfl⟩
    · exact ⟨b, one_dvd b, dvd_rfl, fun r _ h => h⟩
    rcases eq_one_or b with rfl | ⟨t, b', rfl⟩
    · exact ⟨of s * a', dvd_rfl, one_dvd _, fun r h _ => h⟩
    -- the case of a common first letter
    have key : ∀ (s : B) (x y p : ArtinMonoid M), len p ≤ n + 1 → of s * x ∣ p → of s * y ∣ p →
        ∃ j, of s * x ∣ of s * j ∧ of s * y ∣ of s * j ∧
          ∀ r, of s * x ∣ r → of s * y ∣ r → of s * j ∣ r := by
      rintro s x y p hp ⟨p', rfl⟩ hy
      rw [mul_assoc, len_mul, len_of] at hp
      rw [mul_assoc, mul_dvd_mul_left_iff'] at hy
      obtain ⟨j, j1, j2, j3⟩ := ih x y _ (by omega) (dvd_mul_right x p') hy
      refine ⟨j, mul_dvd_mul_left_iff'.2 j1, mul_dvd_mul_left_iff'.2 j2, ?_⟩
      rintro _ ⟨r, rfl⟩ hr
      rw [mul_assoc, mul_dvd_mul_left_iff'] at hr ⊢
      exact j3 _ (dvd_mul_right x r) hr
    by_cases hst : s = t
    · subst hst
      obtain ⟨j, h⟩ := key s a' b' q hq ha hb
      exact ⟨_, h⟩
    have dl : ∀ {x y p : ArtinMonoid M}, x * y ∣ p → x ∣ p := fun h => (dvd_mul_right _ _).trans h
    obtain ⟨h0, hbr⟩ := braidOf_dvd hst (dl ha) (dl hb)
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := of_dvd_braidOf hst h0
    obtain ⟨p, p1, p2, p3⟩ := key s a' x q hq ha (by rwa [← hx])
    obtain ⟨u, u1, u2, u3⟩ := key t b' y q hq hb (by rwa [← hy])
    rw [← hx] at p2 p3
    rw [← hy] at u2 u3
    have q1 := p3 q ha hbr
    have q2 := u3 q hb hbr
    obtain ⟨j, j1, j2, j3⟩ : ∃ j, of s * p ∣ j ∧ of t * u ∣ j ∧
        ∀ r, of s * p ∣ r → of t * u ∣ r → j ∣ r := by
      obtain ⟨p', hp'⟩ := p2
      obtain ⟨u', hu'⟩ := u2
      rw [hx, mul_assoc] at hp' hu'
      rw [hp'] at q1 ⊢
      rw [hu'] at q2 ⊢
      obtain ⟨j, h⟩ := key s (x * p') (x * u') q hq q1 q2
      exact ⟨_, h⟩
    refine ⟨j, p1.trans j1, u1.trans j2, fun r hr1 hr2 => ?_⟩
    have hr3 := (braidOf_dvd hst (dl hr1) (dl hr2)).2
    exact j3 r (p3 r hr1 hr3) (u3 r hr2 hr3)

/-- Greatest common divisors exist. -/
theorem exists_gcd (a b : ArtinMonoid M) : ∃ d, d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d := by
  classical
  have hex : ∃ n, ∃ d, d ∣ a ∧ d ∣ b ∧ len a - len d = n := ⟨_, 1, one_dvd a, one_dvd b, rfl⟩
  obtain ⟨d, h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨d, h1, h2, fun c hc hc' => ?_⟩
  obtain ⟨j, ⟨r, j1⟩, j2, j3⟩ := exists_lcm _ d c a le_rfl h1 hc
  have h4 := j3 a h1 hc
  have h5 := Nat.find_min' hex ⟨j, h4, j3 b h2 hc', rfl⟩
  have h6 := len_le_of_dvd h4
  have h7 := congrArg len j1
  rw [len_mul] at h7
  have : r = 1 := len_eq_zero.1 (by omega)
  rw [this, mul_one] at j1
  rwa [← j1]

end ArtinMonoid

end PropA
