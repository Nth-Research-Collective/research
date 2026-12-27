import C01.Survive
import C01.Omega
set_option linter.all false

/-! # The infinite branch of a code with infinitely many leaves

If `u ∈ Ω` has infinitely many present indices, then for every `k` all present indices beyond some `N`
have words that start with the same `k` triples. -/

open Filter Topology Set

noncomputable section

namespace C01

/-- Put a list of triples in front of a word. -/
def Word.app (π : List (ℕ × ℕ × ℕ∞)) (w : Word) : Word := π.foldr (fun x w => Word.cons x.1 x.2.1 x.2.2 w) w

lemma Word.app_append (π π' : List (ℕ × ℕ × ℕ∞)) (w : Word) :
    Word.app (π ++ π') w = Word.app π (Word.app π' w) := by simp [Word.app]

namespace Tree

lemma leaf_code_word {s : Bool} {i k : ℕ+} {w : Word} (h : (leaf s i).code k = w) (x : ℕ × ℕ × ℕ∞) (w' : Word) :
    w ≠ Word.cons x.1 x.2.1 x.2.2 w' := by
  rintro rfl
  rw [code] at h
  split_ifs at h
  · have h1 := OnePoint.coe_injective h
    have h2 := congrArg (fun w : Word => w.1.2) h1
    simp [Word.cons] at h2
  · exact absurd h (OnePoint.infty_ne_coe _)

/-- If all words of leaves start with `π`, then all leaves are below one branch of `π.length` slots. -/
lemma thin_of_prefix (π : List (ℕ × ℕ × ℕ∞)) : ∀ u : Tree, u.Admissible →
    (∀ i (w : Word), u.code i = w → ∃ w', w = Word.app π w') → Thin π.length u := by
  induction π with
  | nil => intro u _ _; trivial
  | cons x π ih =>
    intro u hu h
    cases u with
    | empty => trivial
    | leaf s i =>
      obtain ⟨w', hw⟩ := h i ⟨(s, []), Fin.elim0⟩ (by simp [code])
      exact leaf_code_word (s := s) (i := i) (k := i) (by simp [code]) x _ hw
    | node p n c =>
      have key : ∀ j, ∀ i ∈ (c j).support, (j : ℕ) = x.2.1 ∧
          ∀ w : Word, (c j).code i = w → ∃ w', w = Word.app π w' := by
        intro j i hi
        have h1 := code_node hu hi
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 ((code_ne_infty _ _).2 hi)
        rw [← hw, OnePoint.map_some] at h1
        obtain ⟨w', hw'⟩ := h i _ h1
        have h2 := Word.cons_inj.1 (hw' : _ = Word.cons x.1 x.2.1 x.2.2 (Word.app π w'))
        refine ⟨h2.2.1, fun v hv => ⟨w', ?_⟩⟩
        rw [← hw] at hv
        rw [← OnePoint.coe_injective hv, h2.2.2.2]; rfl
      by_cases he : ∃ j, (c j).support ≠ ∅
      · obtain ⟨j, hj⟩ := he
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hj
        refine ⟨j, fun k hk => ?_, ih _ (hu.2.2.1 j) fun i w hw => ?_⟩
        · by_contra h1
          obtain ⟨i', hi'⟩ := nonempty_iff_ne_empty.2 h1
          exact hk (Fin.ext ((key k i' hi').1.trans (key j i hi).1.symm))
        · exact (key j i ((code_ne_infty _ _).1 (by rw [hw]; exact OnePoint.coe_ne_infty _))).2 w hw
      · push Not at he
        have hn : 0 < n := by have := hu.2.1; omega
        refine ⟨⟨0, hn⟩, fun k _ => he k, ih _ (hu.2.2.1 _) fun i w hw => ?_⟩
        have := (code_ne_infty (c ⟨0, hn⟩) i).1 (by rw [hw]; exact OnePoint.coe_ne_infty _)
        rw [he] at this; exact absurd this (notMem_empty _)

/-- Two leaves below the same prefix branch at the same vertex. -/
lemma pair_words (π : List (ℕ × ℕ × ℕ∞)) : ∀ u : Tree, u.Admissible → ∀ i i' : ℕ+, i < i' →
    ∀ a a' : Word, u.code i = Word.app π a → u.code i' = Word.app π a' →
      ∃ (n j j' : ℕ) (p : ℕ∞) (b b' : Word), a = Word.cons n j p b ∧ a' = Word.cons n j' p b' ∧ j ≤ j' ∧ j' < n := by
  induction π with
  | nil =>
    intro u hu i i' hii a a' ha ha'
    have hi : i ∈ u.support := (code_ne_infty _ _).1 (by rw [ha]; exact OnePoint.coe_ne_infty _)
    have hi' : i' ∈ u.support := (code_ne_infty _ _).1 (by rw [ha']; exact OnePoint.coe_ne_infty _)
    cases u with
    | empty => exact absurd hi (notMem_empty _)
    | leaf s k => exact absurd (hi.trans hi'.symm) hii.ne
    | node p n c =>
      obtain ⟨j, w, hj, -, hw⟩ := code_node_word hu hi
      obtain ⟨j', w', hj', -, hw'⟩ := code_node_word hu hi'
      refine ⟨n, j, j', p, w, w', OnePoint.coe_injective (ha.symm.trans hw), OnePoint.coe_injective (ha'.symm.trans hw'), ?_, j'.2⟩
      by_contra h
      exact absurd (hu.2.2.2.1 j' j (by simpa using h) i' hj' i hj) (not_lt.2 hii.le)
  | cons x π ih =>
    intro u hu i i' hii a a' ha ha'
    have hi : i ∈ u.support := (code_ne_infty _ _).1 (by rw [ha]; exact OnePoint.coe_ne_infty _)
    have hi' : i' ∈ u.support := (code_ne_infty _ _).1 (by rw [ha']; exact OnePoint.coe_ne_infty _)
    cases u with
    | empty => exact absurd hi (notMem_empty _)
    | leaf s k => exact absurd (hi.trans hi'.symm) hii.ne
    | node p n c =>
      obtain ⟨j, w, hj, hc, hw⟩ := code_node_word hu hi
      obtain ⟨j', w', hj', hc', hw'⟩ := code_node_word hu hi'
      have h1 := Word.cons_inj.1 (OnePoint.coe_injective (hw.symm.trans ha) : _ = Word.cons x.1 x.2.1 x.2.2 (Word.app π a))
      have h2 := Word.cons_inj.1 (OnePoint.coe_injective (hw'.symm.trans ha') : _ = Word.cons x.1 x.2.1 x.2.2 (Word.app π a'))
      have hjj : j' = j := Fin.ext (h2.2.1.trans h1.2.1.symm)
      subst hjj
      exact ih _ (hu.2.2.1 j') i i' hii a a' (by rw [hc, h1.2.2.2]) (by rw [hc', h2.2.2.2])

end Tree

lemma omega_pair_words {u : ℕ+ → Letter} (hu : u ∈ Omega) (π : List (ℕ × ℕ × ℕ∞)) {i i' : ℕ+} (h : i < i')
    {a a' : Word} (ha : u i = Word.app π a) (ha' : u i' = Word.app π a') :
      ∃ (n j j' : ℕ) (p : ℕ∞) (b b' : Word), a = Word.cons n j p b ∧ a' = Word.cons n j' p b' ∧ j ≤ j' ∧ j' < n := by
  obtain ⟨w, hw, hc⟩ := exists_tree hu {i, i'}
  refine Tree.pair_words π w hw i i' h a a' ?_ ?_
  · rw [hc, restrictCode_apply (by simp), ha]
  · rw [hc, restrictCode_apply (by simp), ha']

/-- The common prefix of length `k`. -/
theorem exists_prefix {u : ℕ+ → Letter} (hu : u ∈ Omega) (hinf : {i | u i ≠ OnePoint.infty}.Infinite) (k : ℕ) :
    ∃ (π : List (ℕ × ℕ × ℕ∞)) (N : ℕ+), π.length = k ∧
      ∀ i, N < i → ∀ w : Word, u i = w → ∃ w', w = Word.app π w' := by
  induction k with
  | zero => exact ⟨[], 1, rfl, fun i _ w _ => ⟨w, rfl⟩⟩
  | succ k ih =>
    obtain ⟨π, N, hπ, hN⟩ := ih
    have hex : ∀ M : ℕ+, ∃ i, M < i ∧ ∃ w : Word, u i = w := by
      intro M
      obtain ⟨i, hi, hiM⟩ := hinf.exists_gt M
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hi
      exact ⟨i, hiM, w, hw.symm⟩
    obtain ⟨i0, hi0, w0, hw0⟩ := hex N
    obtain ⟨a0, rfl⟩ := hN i0 hi0 w0 hw0
    obtain ⟨i1, hi1, w1, hw1⟩ := hex i0
    obtain ⟨a1, rfl⟩ := hN i1 (hi0.trans hi1) w1 hw1
    obtain ⟨n, j0, -, p, b0, -, rfl, -, -, -⟩ := omega_pair_words hu π hi1 hw0 hw1
    -- the slot numbers of the later indices
    have hslot : ∀ i, i0 < i → ∀ w : Word, u i = w → ∃ j b, w = Word.app π (Word.cons n j p b) ∧ j < n := by
      intro i hi w hw
      obtain ⟨a, rfl⟩ := hN i (hi0.trans hi) w hw
      obtain ⟨n', j, j', p', b, b', h1, h2, -, h4⟩ := omega_pair_words hu π hi hw0 hw
      obtain ⟨rfl, -, rfl, -⟩ := Word.cons_inj.1 h1
      exact ⟨j', b', by rw [h2], h4⟩
    -- the largest slot that occurs
    let S : Set ℕ := {j | ∃ i, i0 < i ∧ ∃ b, u i = Word.app π (Word.cons n j p b)}
    have hSne : S.Nonempty := by
      obtain ⟨j, b, h1, -⟩ := hslot i1 hi1 _ hw1
      exact ⟨j, i1, hi1, b, by rw [hw1, h1]⟩
    have hSb : BddAbove S := by
      refine ⟨n, ?_⟩
      rintro j ⟨i, hi, b, hb⟩
      obtain ⟨j', b', h1, h2⟩ := hslot i hi _ hb
      have h3 := omega_pair_words hu π hi hw0 hb
      obtain ⟨n', x, j'', p', c, c', h4, h5, -, h6⟩ := h3
      obtain ⟨rfl, -, -, -⟩ := Word.cons_inj.1 h4
      obtain ⟨-, rfl, -, -⟩ := Word.cons_inj.1 h5
      exact h6.le
    obtain ⟨i2, hi2, b2, hb2⟩ := Nat.sSup_mem hSne hSb
    refine ⟨π ++ [(n, sSup S, p)], i2, by simp [hπ], fun i hi w hw => ?_⟩
    obtain ⟨j, b, rfl, -⟩ := hslot i (hi2.trans hi) w hw
    have h1 : j ≤ sSup S := le_csSup hSb ⟨i, hi2.trans hi, b, hw⟩
    obtain ⟨n', x, y, p', c, c', h4, h5, h6, -⟩ := omega_pair_words hu π hi hb2 hw
    obtain ⟨-, h7, -, -⟩ := Word.cons_inj.1 h4
    obtain ⟨-, h8, -, -⟩ := Word.cons_inj.1 h5
    have h9 : j = sSup S := le_antisymm h1 (by omega)
    exact ⟨b, by rw [Word.app_append, ← h9]; rfl⟩

end C01
