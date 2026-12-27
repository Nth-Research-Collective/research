import Exchange
import CoxOrder

/-!
# Parabolic subgroups, rank two, and gates in the weak order
-/

open List

namespace PropA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The lengths add in the product `u * v`. -/
def Adds (u v : W) : Prop := cs.length (u * v) = cs.length u + cs.length v

/-- `d` is shortest in its coset `d W_J`. -/
def IsMin (J : Set B) (d : W) : Prop :=
  ∀ ω : List B, (∀ i ∈ ω, i ∈ J) → cs.length d ≤ cs.length (d * cs.wordProd ω)

/-- Each word shortens to a reduced word with letters from the same set. -/
lemma exists_reduced_word (J : Set B) (ω : List B) (h : ∀ i ∈ ω, i ∈ J) :
    ∃ ω' : List B, (∀ i ∈ ω', i ∈ J) ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω := by
  induction ω using List.reverseRecOn with
  | nil => exact ⟨[], by simp, by simp [CoxeterSystem.IsReduced], rfl⟩
  | append_singleton ω i ih =>
    obtain ⟨ω', h1, h2, h3⟩ := ih fun j hj => h j (by simp [hj])
    have hi : i ∈ J := h i (by simp)
    rcases cs.length_mul_simple (cs.wordProd ω') i with h4 | h4
    · refine ⟨ω' ++ [i], ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_append.1 hj with hj | hj
        · exact h1 j hj
        · rw [mem_singleton.1 hj]; exact hi
      · rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, h4, h2.eq]; simp
      · rw [cs.wordProd_append, cs.wordProd_append, h3]
    · obtain ⟨k, hk, e⟩ := exchange cs ω' (cs.isReflection_simple i) (by omega)
      refine ⟨ω'.eraseIdx k, fun j hj => h1 j ((eraseIdx_sublist _ _).mem hj), ?_, ?_⟩
      · rw [CoxeterSystem.IsReduced, ← e, length_eraseIdx_of_lt hk]
        rw [h2.eq] at h4; omega
      · rw [← e, h3, cs.wordProd_append, cs.wordProd_singleton]

/-- Lengths add over a shortest coset representative. -/
theorem IsMin.length_mul {J : Set B} {d : W} (hd : IsMin cs J d) {ω : List B}
    (hω : cs.IsReduced ω) (h : ∀ i ∈ ω, i ∈ J) :
    cs.length (d * cs.wordProd ω) = cs.length d + ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have hJ : ∀ j ∈ ω, j ∈ J := fun j hj => h j (by simp [hj])
    have h1 := ih hω' hJ
    rw [cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc]
    rcases cs.length_mul_simple (d * cs.wordProd ω) i with h2 | h2
    · rw [h2, h1]; simp; omega
    · exfalso
      obtain ⟨δ, hδ, rfl⟩ := cs.exists_isReduced d
      rw [← cs.wordProd_append] at h2
      obtain ⟨k, hk, e⟩ := exchange cs (δ ++ ω) (cs.isReflection_simple i) (by omega)
      rcases lt_or_ge k δ.length with hk' | hk'
      · rw [eraseIdx_append_of_lt_length hk', cs.wordProd_append, cs.wordProd_append] at e
        have h3 := hd (ω ++ [i] ++ ω.reverse) (by
          intro j hj
          simp only [mem_append, mem_singleton, mem_reverse, or_assoc] at hj
          rcases hj with hj | rfl | hj
          exacts [hJ j hj, h j (by simp), hJ j hj])
        have e2 : cs.wordProd δ * cs.wordProd (ω ++ [i] ++ ω.reverse) =
            cs.wordProd (δ.eraseIdx k) := by
          rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_reverse,
            ← mul_assoc, ← mul_assoc, e, mul_inv_cancel_right]
        rw [e2, hδ.eq] at h3
        have h4 := cs.length_wordProd_le (δ.eraseIdx k)
        rw [length_eraseIdx_of_lt hk'] at h4
        omega
      · rw [eraseIdx_append_of_length_le hk', cs.wordProd_append, cs.wordProd_append, mul_assoc,
          mul_right_inj] at e
        have h3 := hω.eq
        rw [cs.wordProd_append, cs.wordProd_singleton, e] at h3
        have h4 := cs.length_wordProd_le (ω.eraseIdx (k - δ.length))
        have h5 := length_eraseIdx_le ω (k - δ.length)
        simp at h3
        omega

/-- The decomposition of an element along a parabolic subgroup. -/
lemma exists_isMin (J : Set B) (w : W) : ∃ (d : W) (ω : List B), IsMin cs J d ∧
    (∀ i ∈ ω, i ∈ J) ∧ cs.IsReduced ω ∧ w = d * cs.wordProd ω := by
  classical
  have hex : ∃ n, ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.length (w * cs.wordProd ω) = n :=
    ⟨_, [], by simp, rfl⟩
  obtain ⟨ω, h1, h2⟩ := Nat.find_spec hex
  obtain ⟨ω', h3, h4, h5⟩ := exists_reduced_word cs J ω.reverse fun i hi => h1 i (by simpa using hi)
  refine ⟨w * cs.wordProd ω, ω', fun ν hν => ?_, h3, h4, by rw [h5, cs.wordProd_reverse]; group⟩
  rw [h2]
  refine Nat.find_min' hex ⟨ω ++ ν, fun i hi => ?_, by rw [cs.wordProd_append, mul_assoc]⟩
  rcases mem_append.1 hi with hi | hi
  exacts [h1 i hi, hν i hi]

/-- It is enough to test the generators. -/
lemma isMin_iff (J : Set B) (d : W) :
    IsMin cs J d ↔ ∀ i ∈ J, cs.length (d * cs.simple i) = cs.length d + 1 := by
  constructor
  · intro h i hi
    have := h.length_mul (ω := [i]) cs (by simp [CoxeterSystem.IsReduced]) (by simpa using hi)
    simpa using this
  · intro h
    obtain ⟨d', ω, h1, h2, h3, rfl⟩ := exists_isMin cs J d
    rcases List.eq_nil_or_concat ω with rfl | ⟨ω, i, rfl⟩
    · simpa using h1
    · exfalso
      rw [concat_eq_append] at h2 h3 h
      have a1 := h1.length_mul cs h3 h2
      have hω' : cs.IsReduced ω := by simpa using h3.take ω.length
      have a2 := h1.length_mul cs hω' fun j hj => h2 j (by simp [hj])
      have a3 := h i (h2 i (by simp))
      rw [a1, cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc,
        cs.simple_mul_simple_cancel_right, a2] at a3
      simp at a3
      omega

/-- The parity of the length of a word is determined by its product. -/
lemma length_mod_two {ω ω' : List B} (h : cs.wordProd ω = cs.wordProd ω') :
    ω.length % 2 = ω'.length % 2 := by
  have h1 : ∀ ω : List B, cs.lengthParity (cs.wordProd ω) =
      Multiplicative.ofAdd (ω.length : ZMod 2) := fun ω => by
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [cs.wordProd_cons, map_mul, ih, cs.lengthParity_simple, ← ofAdd_add]
      congr 1; push_cast [length_cons]; ring
  have h2 := h1 ω
  rw [h, h1] at h2
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).1 (Multiplicative.ofAdd.injective h2)).symm

/-! ### Rank two -/

section RankTwo

variable {s t : B}

open CoxeterSystem in
/-- A reduced word in two letters is alternating. -/
lemma eq_alternating {ω : List B} (hω : cs.IsReduced ω) (h : ∀ i ∈ ω, i ∈ ({s, t} : Set B)) :
    ω = alternatingWord s t ω.length ∨ ω = alternatingWord t s ω.length := by
  induction ω using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have h1 := ih hω' fun j hj => h j (by simp [hj])
    have h2 : i = s ∨ i = t := h i (by simp)
    -- the last letter of `ω` is not `i`
    have h3 : ∀ ν, ω ≠ ν ++ [i] := by
      rintro ν rfl
      have := hω.eq
      rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton,
        cs.simple_mul_simple_cancel_right] at this
      have h4 := cs.length_wordProd_le ν
      simp at this; omega
    rcases Nat.eq_zero_or_pos ω.length with h0 | h0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      rcases h2 with rfl | rfl
      · right; simp [alternatingWord]
      · left; simp [alternatingWord]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    simp only [length_append, length_singleton, alternatingWord_succ, concat_eq_append]
    rw [hn, alternatingWord_succ, alternatingWord_succ, concat_eq_append, concat_eq_append] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with rfl | rfl
    · right; congr 1; rw [hn, alternatingWord_succ, concat_eq_append]; exact h1
    · exact (h3 _ h1).elim
    · exact (h3 _ h1).elim
    · left; congr 1; rw [hn, alternatingWord_succ, concat_eq_append]; exact h1

open CoxeterSystem

lemma prod_alternating_even (n : ℕ) :
    cs.wordProd (alternatingWord s t (2 * n)) = (cs.simple s * cs.simple t) ^ n := by
  rw [cs.prod_alternatingWord_eq_mul_pow]; simp

lemma prod_alternating_odd (n : ℕ) : cs.wordProd (alternatingWord s t (2 * n + 1)) =
    cs.simple t * (cs.simple s * cs.simple t) ^ n := by
  rw [cs.prod_alternatingWord_eq_mul_pow]
  have : (2 * n + 1) / 2 = n := by omega
  simp [this]

/-- The inverse of an alternating product, times an alternating product with the other end. -/
lemma alternating_mul_inv (n k : ℕ) (h : (n + k) % 2 = 0) :
    cs.wordProd (alternatingWord s t n) * (cs.wordProd (alternatingWord t s k))⁻¹ =
      if n % 2 = 0 then (cs.simple s * cs.simple t) ^ ((n + k) / 2)
      else (cs.simple t * cs.simple s) ^ ((n + k) / 2) := by
  have hinv : ∀ n : ℕ, ((cs.simple t * cs.simple s) ^ n)⁻¹ = (cs.simple s * cs.simple t) ^ n :=
    fun n => by rw [← inv_pow, mul_inv_rev, cs.inv_simple, cs.inv_simple]
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [prod_alternating_even, prod_alternating_even, hinv, ← pow_add]
    simp [show (2 * a + 2 * b) / 2 = a + b by omega]
  · omega
  · omega
  · rw [prod_alternating_odd, prod_alternating_odd, mul_inv_rev, hinv, cs.inv_simple]
    rw [show (2 * a + 1 + (2 * b + 1)) / 2 = a + b + 1 by omega]
    simp only [show (2 * a + 1) % 2 = 1 by omega, one_ne_zero, ite_false]
    have : ∀ n : ℕ, cs.simple t * (cs.simple s * cs.simple t) ^ n * cs.simple s =
        (cs.simple t * cs.simple s) ^ (n + 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ (n := n + 1), ← ih, pow_succ]; simp only [mul_assoc]
    rw [← this, pow_add]; simp only [mul_assoc]

variable (hst : s ≠ t)
include hst

/-- Alternating words with different ends and equal products. -/
lemma alternating_eq {n k : ℕ} (hn : 0 < n)
    (h : cs.wordProd (alternatingWord s t n) = cs.wordProd (alternatingWord t s k)) :
    M s t ≠ 0 ∧ 2 * M s t ≤ n + k := by
  have hpar : (n + k) % 2 = 0 := by
    have := length_mod_two cs h
    rw [length_alternatingWord, length_alternatingWord] at this
    omega
  have h1 := alternating_mul_inv cs (s := s) (t := t) n k hpar
  rw [h, mul_inv_cancel] at h1
  have key : ∃ a b : B, a ≠ b ∧ M a b = M s t ∧
      (cs.simple a * cs.simple b) ^ ((n + k) / 2) = 1 := by
    split_ifs at h1
    · exact ⟨s, t, hst, rfl, h1.symm⟩
    · exact ⟨t, s, hst.symm, M.symmetric t s, h1.symm⟩
  obtain ⟨a, b, hab, e, h2⟩ := key
  by_contra hcon
  refine simple_mul_simple_pow_ne cs hab (n := (n + k) / 2) (by omega) ?_ h2
  rw [e]; omega

/-- The alternating word of length `M s t` is reduced. -/
lemma isReduced_alternating {n : ℕ} (hm : M s t = 0 ∨ n ≤ M s t) :
    cs.IsReduced (alternatingWord s t n) := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_reduced_word cs {s, t} (alternatingWord s t n) (by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
    rw [length_alternatingWord] at hk
    rw [getElem_alternatingWord s t n k hk]
    split_ifs <;> simp)
  have hle : ω.length ≤ n := by
    have := cs.length_wordProd_le (alternatingWord s t n)
    rwa [← h3, h2.eq, length_alternatingWord] at this
  suffices h : ω.length = n by
    rw [CoxeterSystem.IsReduced, ← h3, h2.eq, h, length_alternatingWord]
  by_contra hne
  rcases eq_alternating cs h2 h1 with h | h
  · -- same end: cancel
    rw [h] at h3
    set k := ω.length
    obtain ⟨a, b, hab, e, r, hr0, hr, h4⟩ : ∃ a b : B, a ≠ b ∧ M a b = M s t ∧ ∃ r : ℕ, 0 < r ∧
        2 * r ≤ n ∧ (cs.simple a * cs.simple b) ^ r = 1 := by
      have hp : (n + k) % 2 = 0 := by
        have := length_mod_two cs h3
        rw [length_alternatingWord, length_alternatingWord] at this
        omega
      refine ⟨s, t, hst, rfl, (n - k) / 2, by omega, by omega, ?_⟩
      obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' n <;> obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' k <;>
        first | omega | skip
      · rw [ha, hb, prod_alternating_even, prod_alternating_even] at h3
        rw [show (n - k) / 2 = a - b by omega, pow_sub _ (by omega), h3, mul_inv_cancel]
      · rw [ha, hb, prod_alternating_odd, prod_alternating_odd, mul_right_inj] at h3
        rw [show (n - k) / 2 = a - b by omega, pow_sub _ (by omega), h3, mul_inv_cancel]
    exact simple_mul_simple_pow_ne cs hab hr0 (by rw [e]; omega) h4
  · rw [h] at h3
    rcases Nat.eq_zero_or_pos ω.length with h0 | h0
    · rw [h0] at h3
      have := alternating_eq cs hst (n := n) (k := 0) (by omega) (by simpa using h3.symm)
      omega
    · have := alternating_eq cs hst.symm h0 h3
      rw [M.symmetric t s] at this
      omega

/-- An element with two right descents ends in the longest element of the dihedral group. -/
theorem exists_eq_mul_braid {w : W} (hs : cs.length (w * cs.simple s) < cs.length w)
    (ht : cs.length (w * cs.simple t) < cs.length w) : M s t ≠ 0 ∧
    ∃ v, w = v * cs.wordProd (alternatingWord s t (M s t)) ∧
      cs.length w = cs.length v + M s t := by
  obtain ⟨d, ω, h1, h2, h3, rfl⟩ := exists_isMin cs {s, t} w
  -- `π ω` has both right descents
  have key : ∀ r ∈ ({s, t} : Set B), cs.length (d * cs.wordProd ω * cs.simple r) <
      cs.length (d * cs.wordProd ω) → ∃ ν : List B, ν.length + 1 = ω.length ∧
        (∀ i ∈ ν, i ∈ ({s, t} : Set B)) ∧ cs.wordProd (ν ++ [r]) = cs.wordProd ω := by
    intro r hr h
    have h4 : cs.length (cs.wordProd ω * cs.simple r) < cs.length (cs.wordProd ω) := by
      by_contra hcon
      have h5 := (cs.length_mul_simple (cs.wordProd ω) r).resolve_right (by omega)
      have h6 : cs.IsReduced (ω ++ [r]) := by
        rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, h5, h3.eq]; simp
      have h7 := h1.length_mul cs h6 (by
        intro i hi
        rcases mem_append.1 hi with hi | hi
        · exact h2 i hi
        · rw [mem_singleton.1 hi]; exact hr)
      rw [cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc] at h7
      have h8 := h1.length_mul cs h3 h2
      simp at h7; omega
    obtain ⟨k, hk, e⟩ := exchange cs ω (cs.isReflection_simple r) h4
    refine ⟨ω.eraseIdx k, ?_, fun i hi => h2 i ((eraseIdx_sublist _ _).mem hi), ?_⟩
    · rw [length_eraseIdx_of_lt hk]; omega
    · rw [cs.wordProd_append, cs.wordProd_singleton, ← e, cs.simple_mul_simple_cancel_right]
  have alt : ∀ (a b : B), ({a, b} : Set B) = {s, t} → ∀ ν : List B, ν.length + 1 = ω.length →
      (∀ i ∈ ν, i ∈ ({s, t} : Set B)) → cs.wordProd (ν ++ [b]) = cs.wordProd ω →
        cs.wordProd (alternatingWord a b ω.length) = cs.wordProd ω := by
    intro a b hab ν hν1 hν2 hν3
    have hb : b ∈ ({s, t} : Set B) := by rw [← hab]; simp
    have hr : cs.IsReduced (ν ++ [b]) := by
      rw [CoxeterSystem.IsReduced, hν3, h3.eq]; simp [hν1]
    have := eq_alternating cs (s := a) (t := b) hr (by
      intro i hi
      rw [hab]
      rcases mem_append.1 hi with hi | hi
      · exact hν2 i hi
      · rw [mem_singleton.1 hi]; exact hb)
    have hl : (ν ++ [b]).length = ω.length := by simp [hν1]
    rw [hl] at this
    rw [← hν3]
    rcases this with h | h
    · rw [← h]
    · -- the last letter is `b` and also `a`
      rw [← hν1, alternatingWord_succ, concat_eq_append] at h
      have hba := (List.append_inj' h rfl).2
      have : b = a := by simpa using hba
      subst this
      rw [← hν1, alternatingWord_succ, concat_eq_append, h]
  obtain ⟨ν, a1, a2, a3⟩ := key s (by simp) hs
  obtain ⟨ν', b1, b2, b3⟩ := key t (by simp) ht
  have c1 := alt t s (Set.pair_comm _ _) ν a1 a2 a3
  have c2 := alt s t rfl ν' b1 b2 b3
  obtain ⟨h5, h6⟩ := alternating_eq cs hst (n := ω.length) (k := ω.length) (by omega)
    (c2.trans c1.symm)
  have h7 : ω.length ≤ M s t := by
    by_contra hcon
    refine cs.not_isReduced_alternatingWord s t h5 (not_le.1 hcon) ?_
    rw [CoxeterSystem.IsReduced, c2, h3.eq, length_alternatingWord]
  have h8 : ω.length = M s t := by omega
  exact ⟨h5, d, by rw [← h8, c2], by rw [h1.length_mul cs h3 h2, h8]⟩

/-- Two right ascents: the lengths add with the longest element of the dihedral group. -/
theorem length_mul_braid {v : W} (hs : cs.length (v * cs.simple s) = cs.length v + 1)
    (ht : cs.length (v * cs.simple t) = cs.length v + 1) :
    cs.length (v * cs.wordProd (alternatingWord s t (M s t))) = cs.length v + M s t := by
  have h1 : IsMin cs {s, t} v := (isMin_iff cs _ _).2 (by rintro i (rfl | rfl) <;> assumption)
  have h2 := h1.length_mul cs (isReduced_alternating cs hst (n := M s t) (Or.inr le_rfl)) (by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
    rw [length_alternatingWord] at hk
    rw [getElem_alternatingWord s t _ k hk]
    split_ifs <;> simp)
  rwa [length_alternatingWord] at h2

end RankTwo

end PropA
