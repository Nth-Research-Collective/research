import Parabolic

/-!
# Gates in the weak order, and Matsumoto's theorem

`Pre u w`: `u` is a prefix of `w` (weak order). A prefix-closed set with the local join property
has a greatest element. Two reduced words of the same element give the same product in each monoid
where the braid relations hold.
-/

open List CoxeterSystem

namespace PropA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `u` is a prefix of `w`: `w = u * v` with lengths that add. -/
def Pre (u w : W) : Prop := cs.length w = cs.length u + cs.length (u⁻¹ * w)

/-- The longest element of the dihedral subgroup of `s` and `t`. -/
noncomputable def braidElt (s t : B) : W := cs.wordProd (alternatingWord s t (M s t))

lemma Pre.refl (w : W) : Pre cs w w := by simp [Pre]

lemma one_pre (w : W) : Pre cs 1 w := by simp [Pre]

lemma Pre.of_adds {u v : W} (h : Adds cs u v) : Pre cs u (u * v) := by
  rw [Pre, inv_mul_cancel_left]; exact h

lemma Pre.adds {u w : W} (h : Pre cs u w) : Adds cs u (u⁻¹ * w) := by
  rw [Adds, mul_inv_cancel_left]; exact h

variable {cs}

lemma Pre.length_le {u w : W} (h : Pre cs u w) : cs.length u ≤ cs.length w := by
  rw [Pre] at h; omega

lemma Pre.trans {u v w : W} (h1 : Pre cs u v) (h2 : Pre cs v w) : Pre cs u w := by
  rw [Pre] at *
  have h3 := cs.length_mul_le (u⁻¹ * v) (v⁻¹ * w)
  have h4 := cs.length_mul_le u (u⁻¹ * w)
  rw [show u⁻¹ * v * (v⁻¹ * w) = u⁻¹ * w by group] at h3
  rw [mul_inv_cancel_left] at h4
  omega

lemma Pre.antisymm {u v : W} (h1 : Pre cs u v) (h2 : Pre cs v u) : u = v := by
  have h3 := h1.length_le; have h4 := h2.length_le
  rw [Pre] at h1
  have : u⁻¹ * v = 1 := cs.length_eq_zero_iff.1 (by omega)
  exact inv_mul_eq_one.1 this

/-- Prefixes are preserved by a prolongation on the left with lengths that add. -/
lemma Pre.mul_left {u z w : W} (h : Pre cs z w) (hw : Adds cs u w) : Pre cs (u * z) (u * w) := by
  rw [Pre, Adds] at *
  have h1 := cs.length_mul_le u z
  have h2 := cs.length_mul_le (u * z) (z⁻¹ * w)
  rw [show u * z * (z⁻¹ * w) = u * w by group] at h2
  rw [show (u * z)⁻¹ * (u * w) = z⁻¹ * w by group]
  omega

lemma Adds.of_pre {u z w : W} (h : Pre cs z w) (hw : Adds cs u w) : Adds cs u z := by
  rw [Pre, Adds] at *
  have h1 := cs.length_mul_le u z
  have h2 := cs.length_mul_le (u * z) (z⁻¹ * w)
  rw [show u * z * (z⁻¹ * w) = u * w by group] at h2
  omega

lemma Pre.of_mul_left {u z w : W} (h : Pre cs (u * z) (u * w)) (hz : Adds cs u z)
    (hw : Adds cs u w) : Pre cs z w := by
  rw [Pre, Adds] at *
  rw [show (u * z)⁻¹ * (u * w) = z⁻¹ * w by group] at h
  omega

lemma Pre.inv_mul {u v w : W} (h1 : Pre cs u v) (h2 : Pre cs v w) :
    Pre cs (u⁻¹ * v) (u⁻¹ * w) := by
  have h3 := h1.trans h2
  rw [Pre] at *
  rw [show (u⁻¹ * v)⁻¹ * (u⁻¹ * w) = v⁻¹ * w by group]
  omega

lemma pre_simple_iff {s : B} {w : W} :
    Pre cs (cs.simple s) w ↔ cs.length (cs.simple s * w) < cs.length w := by
  rw [Pre, cs.length_simple, cs.inv_simple]
  have := cs.length_simple_mul w s
  omega

lemma adds_simple_iff {s : B} {w : W} :
    Adds cs w (cs.simple s) ↔ cs.length (w * cs.simple s) = cs.length w + 1 := by
  rw [Adds, cs.length_simple]

/-- If `z` is a proper prefix of `x`, then some `z s` is a longer prefix of `x`. -/
lemma Pre.exists_step {z x : W} (h : Pre cs z x) (hne : z ≠ x) :
    ∃ s, cs.length (z * cs.simple s) = cs.length z + 1 ∧ Pre cs (z * cs.simple s) x := by
  have h1 : z⁻¹ * x ≠ 1 := fun e => hne (inv_mul_eq_one.1 e)
  obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one h1
  have h2 : Pre cs (cs.simple s) (z⁻¹ * x) := pre_simple_iff.2 hs
  have h3 := h2.mul_left h.adds
  rw [mul_inv_cancel_left] at h3
  exact ⟨s, adds_simple_iff.1 (h.adds.of_pre h2), h3⟩

lemma length_braidElt {s t : B} (hst : s ≠ t) : cs.length (braidElt cs s t) = M s t := by
  rw [braidElt, (isReduced_alternating cs hst (Or.inr le_rfl)).eq, length_alternatingWord]

lemma braidElt_comm (s t : B) : braidElt cs s t = braidElt cs t s := cs.wordProd_braidWord_eq s t

/-- An element with two left descents starts with the longest element of the dihedral group. -/
theorem braid_pre {s t : B} (hst : s ≠ t) {w : W} (hs : Pre cs (cs.simple s) w)
    (ht : Pre cs (cs.simple t) w) : M s t ≠ 0 ∧ Pre cs (braidElt cs s t) w := by
  have hinv : ∀ r, Pre cs (cs.simple r) w → cs.length (w⁻¹ * cs.simple r) < cs.length w⁻¹ :=
    fun r hr => by
      have := pre_simple_iff.1 hr
      rw [cs.length_inv, ← cs.length_inv (w⁻¹ * _), mul_inv_rev, inv_inv, cs.inv_simple]
      exact this
  obtain ⟨h0, v, hv, hl⟩ := exists_eq_mul_braid cs hst (hinv s hs) (hinv t ht)
  refine ⟨h0, ?_⟩
  rw [cs.length_inv] at hl
  -- the inverse of the longest element is itself
  have hbi : (braidElt cs s t)⁻¹ = braidElt cs s t := by
    rw [braidElt, ← cs.wordProd_reverse]
    have hr := (isReduced_alternating cs hst (Or.inr le_rfl : M s t = 0 ∨ M s t ≤ M s t)).reverse
    rcases eq_alternating cs (s := s) (t := t) hr (by
      intro i hi
      rw [mem_reverse] at hi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
      rw [length_alternatingWord] at hk
      rw [getElem_alternatingWord s t _ k hk]
      split_ifs <;> simp) with h | h
    · rw [h]; simp
    · rw [h, length_reverse, length_alternatingWord]
      exact (cs.wordProd_braidWord_eq s t).symm ▸ by rw [braidWord, M.symmetric t s]
  have hw : w = braidElt cs s t * v⁻¹ := by
    rw [← inv_inj, hv, mul_inv_rev, inv_inv, hbi]; rfl
  rw [hw, Pre, inv_mul_cancel_left, length_braidElt hst, cs.length_inv, ← hw]
  omega

/-- Two right ascents. -/
theorem adds_braid {s t : B} (hst : s ≠ t) {v : W} (hs : Adds cs v (cs.simple s))
    (ht : Adds cs v (cs.simple t)) : Adds cs v (braidElt cs s t) := by
  rw [Adds, length_braidElt hst]
  exact length_mul_braid cs hst (adds_simple_iff.1 hs) (adds_simple_iff.1 ht)

lemma simple_pre_braid {s t : B} (hst : s ≠ t) (h0 : M s t ≠ 0) :
    Pre cs (cs.simple s) (braidElt cs s t) ∧ Pre cs (cs.simple t) (braidElt cs s t) := by
  have key : ∀ a b : B, a ≠ b → M a b ≠ 0 → ∃ r ∈ ({a, b} : Set B), r = (if Even (M a b - 1)
      then b else a) ∧ Pre cs (cs.simple r) (braidElt cs a b) := by
    intro a b hab h0
    refine ⟨if Even (M a b - 1) then b else a, by split_ifs <;> simp, rfl, ?_⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [pre_simple_iff, length_braidElt hab, braidElt, hn, Nat.succ_eq_add_one,
      alternatingWord_succ', cs.wordProd_cons, Nat.add_sub_cancel, cs.simple_mul_simple_cancel_left]
    have := cs.length_wordProd_le (alternatingWord a b n)
    rw [length_alternatingWord] at this
    omega
  obtain ⟨r, -, h1, h2⟩ := key s t hst h0
  obtain ⟨r', -, h3, h4⟩ := key t s hst.symm (by rwa [M.symmetric t s])
  rw [M.symmetric t s] at h3
  rw [braidElt_comm t s] at h4
  split_ifs at h1 h3 <;> subst h1 h3 <;> exact ⟨by assumption, by assumption⟩

/-- A prefix-closed set of bounded length with the local join property has a greatest element. -/
theorem exists_greatest (Z : W → Prop) (h1 : Z 1) (hpre : ∀ u w, Pre cs u w → Z w → Z u)
    (N : ℕ) (hN : ∀ w, Z w → cs.length w ≤ N)
    (hjoin : ∀ z s t, s ≠ t → Adds cs z (cs.simple s) → Adds cs z (cs.simple t) →
      Z (z * cs.simple s) → Z (z * cs.simple t) → M s t ≠ 0 ∧ Z (z * braidElt cs s t)) :
    ∃ g, Z g ∧ ∀ z, Z z → Pre cs z g := by
  have key : ∀ n z, N - cs.length z ≤ n → ∀ x y, Z x → Z y → Pre cs z x → Pre cs z y →
      ∃ g, Z g ∧ Pre cs x g ∧ Pre cs y g := by
    intro n
    induction n with
    | zero =>
      intro z hz x y hx hy hzx hzy
      have a1 := hzx.length_le; have a2 := hzy.length_le
      have a3 := hN x hx; have a4 := hN y hy
      have : ∀ v, Z v → Pre cs z v → z = v := fun v hv hzv => by
        by_contra hne
        obtain ⟨s, h2, h3⟩ := hzv.exists_step hne
        have := h3.length_le; have := hN v hv; omega
      obtain rfl := this x hx hzx
      exact ⟨y, hy, hzy, .refl cs y⟩
    | succ n ih =>
      intro z hz x y hx hy hzx hzy
      by_cases e1 : z = x
      · subst e1; exact ⟨y, hy, hzy, .refl cs y⟩
      by_cases e2 : z = y
      · subst e2; exact ⟨x, hx, .refl cs x, hzx⟩
      obtain ⟨s, s1, s2⟩ := hzx.exists_step e1
      obtain ⟨t, t1, t2⟩ := hzy.exists_step e2
      by_cases hst : s = t
      · subst hst; exact ih _ (by omega) x y hx hy s2 t2
      have as := adds_simple_iff.2 s1
      have at' := adds_simple_iff.2 t1
      obtain ⟨h0, hb⟩ := hjoin z s t hst as at' (hpre _ _ s2 hx) (hpre _ _ t2 hy)
      obtain ⟨p1, p2⟩ := simple_pre_braid (cs := cs) hst h0
      have ab := adds_braid hst as at'
      obtain ⟨g1, g2, g3, g4⟩ := ih (z * cs.simple s) (by omega) x _ hx hb s2 (p1.mul_left ab)
      obtain ⟨k1, k2, k3, k4⟩ := ih (z * cs.simple t) (by omega) y _ hy hb t2 (p2.mul_left ab)
      have hbl : cs.length z < cs.length (z * braidElt cs s t) := by
        rw [ab, length_braidElt hst]; omega
      obtain ⟨g, a1, a2, a3⟩ := ih (z * braidElt cs s t) (by omega) g1 k1 g2 k2 g4 k4
      exact ⟨g, a1, g3.trans a2, k3.trans a3⟩
  classical
  have hex : ∃ n, ∃ g, Z g ∧ N - cs.length g = n := ⟨_, 1, h1, rfl⟩
  obtain ⟨g, hg, hn⟩ := Nat.find_spec hex
  refine ⟨g, hg, fun z hz => ?_⟩
  obtain ⟨k, k1, k2, k3⟩ := key N 1 (by omega) g z hg hz (one_pre cs g) (one_pre cs z)
  have h2 := Nat.find_min' hex ⟨k, k1, rfl⟩
  have h3 := k2.length_le
  have h4 := hN k k1
  have h5 := hN g hg
  have h6 : g = k := by
    by_contra hne
    obtain ⟨s, s1, s2⟩ := k2.exists_step hne
    have := s2.length_le
    omega
  rw [h6]; exact k3

/-- The gate: the greatest prefix `z` of `c` such that the lengths add in `u * z`. -/
theorem exists_gate (u c : W) : ∃ z, (Pre cs z c ∧ Adds cs u z) ∧
    ∀ z', Pre cs z' c → Adds cs u z' → Pre cs z' z := by
  obtain ⟨g, hg, h⟩ := exists_greatest (cs := cs) (fun z => Pre cs z c ∧ Adds cs u z)
    ⟨one_pre cs c, by simp [Adds]⟩ (fun a b hab hb => ⟨hab.trans hb.1, hb.2.of_pre hab⟩)
    (cs.length c) (fun w hw => hw.1.length_le) (by
      rintro z s t hst as at' ⟨p1, q1⟩ ⟨p2, q2⟩
      have hz : Pre cs z c := (Pre.of_adds cs as).trans p1
      have k1 := (Pre.of_adds cs as).inv_mul p1
      have k2 := (Pre.of_adds cs at').inv_mul p2
      rw [inv_mul_cancel_left] at k1 k2
      obtain ⟨h0, hb⟩ := braid_pre hst k1 k2
      refine ⟨h0, ?_, ?_⟩
      · have := hb.mul_left hz.adds
        rwa [mul_inv_cancel_left] at this
      · have hu : Adds cs u z := q1.of_pre (Pre.of_adds cs as)
        have r1 : Adds cs (u * z) (cs.simple s) := by
          rw [Adds] at *; rw [mul_assoc, q1, as, hu]; omega
        have r2 : Adds cs (u * z) (cs.simple t) := by
          rw [Adds] at *; rw [mul_assoc, q2, at', hu]; omega
        have r3 := adds_braid hst r1 r2
        have r4 := adds_braid hst as at'
        rw [Adds] at *; rw [← mul_assoc, r3, r4, hu]; omega)
  exact ⟨g, hg, fun z' h1 h2 => h z' ⟨h1, h2⟩⟩

/-- Matsumoto's theorem for the words with letters in `J`. -/
theorem matsumoto {N : Type*} [Monoid N] (J : Set B) (f : B → N)
    (hf : ∀ s ∈ J, ∀ t ∈ J, s ≠ t → M s t ≠ 0 → ((alternatingWord s t (M s t)).map f).prod =
      ((alternatingWord t s (M s t)).map f).prod) :
    ∀ (n : ℕ) (ω ω' : List B), ω.length = n → (∀ i ∈ ω, i ∈ J) → (∀ i ∈ ω', i ∈ J) →
      cs.IsReduced ω → cs.IsReduced ω' → cs.wordProd ω = cs.wordProd ω' →
        (ω.map f).prod = (ω'.map f).prod := by
  intro n
  induction n with
  | zero =>
    intro ω ω' hn h1 h2 h3 h4 h
    obtain rfl := length_eq_zero_iff.1 hn
    have : ω'.length = 0 := by rw [← h4.eq, ← h]; simp
    rw [length_eq_zero_iff.1 this]
  | succ n ih =>
    intro ω ω' hn h1 h2 h3 h4 h
    have hn' : ω'.length = n + 1 := by rw [← h4.eq, ← h, h3.eq, hn]
    obtain ⟨s, ν, rfl⟩ := exists_cons_of_length_eq_add_one hn
    obtain ⟨t, ν', rfl⟩ := exists_cons_of_length_eq_add_one hn'
    have hs : s ∈ J := h1 s (by simp)
    have ht : t ∈ J := h2 t (by simp)
    have hν : cs.IsReduced ν := by simpa using h3.drop 1
    have hν' : cs.IsReduced ν' := by simpa using h4.drop 1
    have hνJ : ∀ i ∈ ν, i ∈ J := fun i hi => h1 i (by simp [hi])
    have hνJ' : ∀ i ∈ ν', i ∈ J := fun i hi => h2 i (by simp [hi])
    have hl : ν.length = n := by simpa using hn
    have hl' : ν'.length = n := by simpa using hn'
    by_cases hst : s = t
    · subst hst
      rw [cs.wordProd_cons, cs.wordProd_cons, mul_right_inj] at h
      rw [map_cons, map_cons, prod_cons, prod_cons, ih ν ν' hl hνJ hνJ' hν hν' h]
    -- the common value starts with the braid
    set w := cs.wordProd (s :: ν) with hw
    have hwl : cs.length w = n + 1 := by rw [h3.eq, hn]
    have p1 : Pre cs (cs.simple s) w := by
      rw [pre_simple_iff, hwl, hw, cs.wordProd_cons, cs.simple_mul_simple_cancel_left, hν.eq]; omega
    have p2 : Pre cs (cs.simple t) w := by
      rw [pre_simple_iff, hwl, h, cs.wordProd_cons, cs.simple_mul_simple_cancel_left, hν'.eq]
      omega
    obtain ⟨h0, hb⟩ := braid_pre hst p1 p2
    have altJ : ∀ a ∈ J, ∀ b ∈ J, ∀ k, ∀ i ∈ alternatingWord a b k, i ∈ J := by
      intro a ha b hb k i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hi
      rw [length_alternatingWord] at hj
      rw [getElem_alternatingWord a b _ j hj]
      split_ifs <;> assumption
    -- a reduced word for the rest
    obtain ⟨ρ, r1, r2, r3⟩ := exists_reduced_word cs J
      ((alternatingWord s t (M s t)).reverse ++ (s :: ν)) (by
        intro i hi
        rcases mem_append.1 hi with hi | hi
        · exact altJ s hs t ht _ i (mem_reverse.1 hi)
        · exact h1 i hi)
    rw [cs.wordProd_append, cs.wordProd_reverse] at r3
    have r3' : cs.wordProd ρ = (braidElt cs s t)⁻¹ * w := r3
    have hbl := length_braidElt (cs := cs) hst
    have hρ : M s t + ρ.length = n + 1 := by
      rw [Pre, hwl, hbl, ← r3', r2.eq] at hb; omega
    -- the braid as a word that starts with a given letter
    have key : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → M a b = M s t → braidElt cs a b = braidElt cs s t →
        ∀ μ : List B, (∀ i ∈ μ, i ∈ J) → cs.IsReduced μ → μ.length = n →
          ∀ r, r = (if Even (M a b - 1) then b else a) → cs.wordProd (r :: μ) = w →
          ((r :: μ).map f).prod = ((alternatingWord a b (M a b)).map f).prod * (ρ.map f).prod := by
      intro a ha b hb' hab hM hbr μ m1 m2 m3 r hr hμ
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hM ▸ h0)
      have halt : alternatingWord a b (M a b) = r :: alternatingWord a b k := by
        rw [hk, Nat.succ_eq_add_one, alternatingWord_succ', hr, hk]; simp
      have e : cs.wordProd μ = cs.wordProd (alternatingWord a b k ++ ρ) := by
        have : cs.simple r * cs.wordProd μ =
            cs.simple r * cs.wordProd (alternatingWord a b k ++ ρ) := by
          rw [← cs.wordProd_cons, hμ, ← cs.wordProd_cons, ← cons_append, ← halt,
            cs.wordProd_append, r3', ← hbr]
          simp [braidElt]
        exact mul_left_cancel this
      have hred : cs.IsReduced (alternatingWord a b k ++ ρ) := by
        rw [CoxeterSystem.IsReduced, ← e, m2.eq, m3, length_append, length_alternatingWord]
        omega
      have := ih μ (alternatingWord a b k ++ ρ) m3 m1 (by
        intro i hi
        rcases mem_append.1 hi with hi | hi
        · exact altJ a ha b hb' _ i hi
        · exact r1 i hi) m2 hred e
      rw [map_cons, prod_cons, this, halt, map_append, prod_append, map_cons, prod_cons, mul_assoc]
    have hst' : M t s = M s t := M.symmetric t s
    have braid2 : braidElt cs t s = braidElt cs s t := braidElt_comm t s
    have fin : ((alternatingWord s t (M s t)).map f).prod * (ρ.map f).prod =
        ((alternatingWord t s (M t s)).map f).prod * (ρ.map f).prod := by
      rw [hst', hf s hs t ht hst h0]
    by_cases hev : Even (M s t - 1)
    · -- the word for `s t` starts with `t`
      rw [key t ht s hs (Ne.symm hst) hst' braid2 ν hνJ hν hl s (by simp [hst', hev]) rfl,
        key s hs t ht hst rfl rfl ν' hνJ' hν' hl' t (by simp [hev]) h.symm, fin]
    · rw [key s hs t ht hst rfl rfl ν hνJ hν hl s (by simp [hev]) rfl,
        key t ht s hs (Ne.symm hst) hst' braid2 ν' hνJ' hν' hl' t (by simp [hst', hev]) h.symm, fin]

end PropA
