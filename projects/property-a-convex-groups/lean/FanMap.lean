import Fan

/-!
# Lemma 4.2

The disk of three polygons maps to a 2-complex with a fan. The map is reduced, and the centre of
the disk is an interior vertex of degree three.
-/

open List

universe u

namespace PropA

namespace TwoComplex

variable {V : Type u} {X : TwoComplex V}

lemma path_succ (c : X.Reading) (j : ℕ) : X.src (X.path c (j + 1)) = X.tgt (X.path c j) := by
  unfold path
  split_ifs
  · rw [Nat.cast_succ, ← add_assoc]; exact X.closed _ _
  · rw [Nat.cast_succ, X.src_rev, ← X.src_rev (X.rev _), X.rev_rev, ← X.closed]
    congr 2; ring

lemma path_congr (c : X.Reading) {j k : ℕ} (h : (j : ZMod (X.len c.1)) = k) :
    X.path c j = X.path c k := by
  unfold path; rw [h]

lemma path_len (c : X.Reading) : X.path c (X.len c.1) = X.path c 0 := path_congr c (by simp)

end TwoComplex

namespace Fan

variable {m : ZMod 3 → ℕ} (hm : ∀ i, 0 < m i)

lemma rv_rv (d : Dt m) : rv (rv d) = d := by rcases d with ⟨i, _ | _⟩ | ⟨e, _ | _⟩ <;> rfl

/-- A reading is determined by its direction and one side. -/
lemma reading_ext {c c' : (cx hm).Reading} (h : c.2.2 = c'.2.2) (j : ℕ)
    (hj : (cx hm).path c j = (cx hm).path c' j) : c = c' := by
  obtain ⟨i, k, b⟩ := c
  obtain ⟨i', k', b'⟩ := c'
  obtain rfl : b = b' := h
  have key : ∀ (i i' : ZMod 3) (k : ZMod (m i + 2)) (k' : ZMod (m i' + 2)) (b : Bool),
      (if b then bdy i (k + (j : ZMod (m i + 2))) else rv (bdy i (k - (j : ZMod (m i + 2))))) =
      (if b then bdy i' (k' + (j : ZMod (m i' + 2))) else rv (bdy i' (k' - (j : ZMod (m i' + 2))))) →
      (⟨i, k⟩ : Σ i, ZMod (m i + 2)) = ⟨i', k'⟩ := by
    intro i i' k k' b h
    cases b
    · have h1 : bdy i (k - (j : ZMod (m i + 2))) = bdy i' (k' - (j : ZMod (m i' + 2))) := by
        have := congrArg rv h
        simpa only [Bool.false_eq_true, ite_false, rv_rv] using this
      have h2 := @bdy_injective m ⟨i, _⟩ ⟨i', _⟩ h1
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h2
      exact congrArg (Sigma.mk i) (sub_left_inj.1 (eq_of_heq h2))
    · have h2 := @bdy_injective m ⟨i, k + (j : ZMod (m i + 2))⟩ ⟨i', k' + (j : ZMod (m i' + 2))⟩ h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h2
      exact congrArg (Sigma.mk i) (add_right_cancel (eq_of_heq h2))
  have h1 := key i i' k k' b hj
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
  rw [eq_of_heq h1]

include hm in
/-- A path that lifts in both directions is one radial edge. -/
lemma radial {i i' : ZMod 3} {k : ZMod (m i + 2)} {k' : ZMod (m i' + 2)} {l : List (Dt m)}
    (h0 : l ≠ []) (h : ∀ j (h : j < l.length), l[j] = bdy i (k + (j : ZMod (m i + 2))))
    (h' : ∀ j (h : j < l.length), l[j] = rv (bdy i' (k' - (j : ZMod (m i' + 2))))) :
    ∃ i b, l = [.inl (i, b)] := by
  have h1 : ∀ j (_ : j < l.length), ∃ i b, l[j] = .inl (i, b) := by
    intro j hj
    have e1 := h j hj
    have e2 := h' j hj
    rcases hd : l[j] with ⟨a, b⟩ | ⟨e, _ | _⟩
    · exact ⟨a, b, rfl⟩
    · exact absurd (e1.symm.trans hd) ((not_side_iff _).2 ⟨e, rfl⟩ i _)
    · refine absurd ?_ ((not_side_iff (.inr (e, false))).2 ⟨e, rfl⟩ i' (k' - (j : ZMod (m i' + 2))))
      rw [← rv_rv (bdy _ _), ← e2, hd]; rfl
  rcases l with _ | ⟨d, _ | ⟨d', l⟩⟩
  · exact absurd rfl h0
  · obtain ⟨a, b, e⟩ := h1 0 (by simp)
    exact ⟨a, b, by rw [← e]; rfl⟩
  · exfalso
    obtain ⟨a, b, e⟩ := h1 0 (by simp)
    obtain ⟨a', b', e'⟩ := h1 1 (by simp)
    have t0 := h 0 (by simp)
    have t1 := h 1 (by simp)
    have f0 := h' 0 (by simp)
    have f1 := h' 1 (by simp)
    rw [e, Nat.cast_zero, add_zero] at t0
    rw [e', Nat.cast_one, bdy_next hm, ← t0] at t1
    rw [e, Nat.cast_zero, sub_zero] at f0
    rw [e', Nat.cast_one] at f1
    have f2 : bdy i' k' = nx hm (bdy i' (k' - 1)) := by rw [← bdy_next hm, sub_add_cancel]
    have f3 := congrArg rv f0
    have f4 := congrArg rv f1
    rw [rv_rv] at f3 f4
    rw [← f3, ← f4] at f2
    cases b
    · obtain ⟨rfl, rfl⟩ : a' = a + 1 ∧ b' = true := by simpa [nx] using t1
      have : a = a + 1 + 1 := by simpa [nx, rv] using f2
      have h3 : (1 + 1 : ZMod 3) = 0 := by
        rw [add_assoc] at this; exact (left_eq_add.1 this)
      exact absurd h3 (by decide)
    · simp [nx] at t1

lemma card_none : Nat.card {d // sr hm d = none} = 3 := by
  have h : ∀ d : Dt m, sr hm d = none → ∃ i, d = .inl (i, true) := by
    rintro (⟨i, _ | _⟩ | ⟨e, _ | _⟩) h
    · simp [sr] at h
    · exact ⟨i, rfl⟩
    · simp [sr] at h
    · simp only [sr] at h; split_ifs at h
  have e : ZMod 3 ≃ {d // sr hm d = none} :=
    Equiv.ofBijective (fun i => ⟨.inl (i, true), rfl⟩)
      ⟨fun i j h => congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h)), fun ⟨d, hd⟩ => by
        obtain ⟨i, rfl⟩ := h d hd; exact ⟨i, rfl⟩⟩
  rw [← Nat.card_congr e]; simp

variable {V : Type u} {X : TwoComplex V} {g : ZMod 3 → X.Dart} {c : ZMod 3 → X.Reading}

/-- The map of the oriented edges. -/
def onD (g : ZMod 3 → X.Dart) (c : ZMod 3 → X.Reading) : Dt m → X.Dart
  | .inl (i, true) => g i
  | .inl (i, false) => X.rev (g i)
  | .inr (e, true) => X.path (c e.1.1) (e.1.2 + 2)
  | .inr (e, false) => X.rev (X.path (c e.1.1) (e.1.2 + 2))

/-- The map of the vertices. -/
def onV (g : ZMod 3 → X.Dart) (c : ZMod 3 → X.Reading) : Option (Ext m) → V
  | none => X.src (g 0)
  | some e => X.tgt (X.path (c e.1.1) (e.1.2 + 2))

/-- The map of the disk to `X`. -/
def toMap (hg : ∀ i j, X.src (g i) = X.src (g j)) (h0 : ∀ i, X.path (c i) 0 = X.rev (g i))
    (h1 : ∀ i, X.path (c i) 1 = g (i + 1)) (hl : ∀ i, X.len (c i).1 = m i + 2) :
    ComplexMap (cx hm) X where
  onV := onV g c
  onD := onD g c
  onF i := (c i).1
  src := by
    have ht : ∀ i, X.tgt (g i) = onV g c (some (tip hm i)) := by
      intro i
      have h2 := X.path_succ (c i) (m i + 1)
      rw [show m i + 1 + 1 = X.len (c i).1 from (hl i).symm, X.path_len, h0, X.src_rev] at h2
      rw [h2]
      show _ = X.tgt (X.path (c i) (m i - 1 + 2))
      rw [show m i - 1 + 2 = m i + 1 by have := hm i; omega]
    rintro (⟨i, _ | _⟩ | ⟨⟨⟨i, j⟩, hj⟩, _ | _⟩)
    · exact (X.src_rev _).trans (ht i)
    · exact hg i 0
    · exact X.src_rev _
    · show X.src (X.path (c i) (j + 2)) = onV g c (sr hm (.inr (⟨(i, j), hj⟩, true)))
      rw [X.path_succ]
      by_cases h : j = 0
      · subst h
        have e : sr hm (.inr (⟨(i, 0), hj⟩, true)) = some (tip hm (i + 1)) := by simp [sr]
        rw [e, ← ht, ← h1]
      · have e : sr hm (.inr (⟨(i, j), hj⟩, true)) =
            some ⟨(i, j - 1), lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ := by simp [sr, h]
        rw [e]
        show _ = X.tgt (X.path (c i) (j - 1 + 2))
        rw [show j - 1 + 2 = j + 1 by omega]
  rev := by
    rintro (⟨i, _ | _⟩ | ⟨e, _ | _⟩)
    exacts [(X.rev_rev _).symm, rfl, (X.rev_rev _).symm, rfl]
  len := hl
  bd i := by
    refine ⟨c i, rfl, fun j => ?_⟩
    have hv : ((j : ZMod (m i + 2))).val = j % (m i + 2) := ZMod.val_natCast _ _
    have hp : X.path (c i) j = X.path (c i) ((j : ZMod (m i + 2))).val :=
      X.path_congr _ (by rw [hv, ← hl i, ZMod.natCast_mod])
    rw [hp]
    have key : ∀ (i : ZMod 3) (k : ZMod (m i + 2)), X.path (c i) k.val = onD g c (bdy i k) := by
      intro i k
      unfold bdy
      split_ifs with a b
      · rw [a, h0]; rfl
      · rw [b, h1]; rfl
      · show _ = X.path (c i) (k.val - 2 + 2)
        rw [show k.val - 2 + 2 = k.val by omega]
    exact key i _

end Fan

/-- Lemma 4.2 for a 2-complex whose polygons have at least three sides. -/
theorem TwoComplex.not_hasFan {V : Type u} {X : TwoComplex V} {piece : List X.Dart → Prop}
    (hlen : ∀ f, 3 ≤ X.len f) (hrev : ∀ d, piece [d] → piece [X.rev d])
    (h : X.SatisfiesT4 piece) : ¬ X.HasFan piece := by
  rintro ⟨g, hg, hp, hc⟩
  choose c h0 h1 using hc
  let m : ZMod 3 → ℕ := fun i => X.len (c i).1 - 2
  have hm : ∀ i, 0 < m i := fun i => by have := hlen (c i).1; show 0 < X.len _ - 2; omega
  have hl : ∀ i, X.len (c i).1 = m i + 2 := fun i => by
    have := hlen (c i).1; show _ = X.len _ - 2 + 2; omega
  refine h (Fan.disk hm) (Fan.toMap hm hg h0 h1 hl) ?_ none ?_ (Fan.card_none hm)
  · intro l hl0 _ ⟨a, a', ha, ha', hne⟩
    have key : ∃ i b, l = [.inl (i, b)] := by
      by_cases hb : a.2.2 = a'.2.2
      · obtain ⟨j, hj⟩ : ∃ j, j < l.length := ⟨0, length_pos_iff.2 hl0⟩
        have := Fan.reading_ext hm hb j ((ha j hj).symm.trans (ha' j hj))
        subst this
        exact absurd ⟨rfl, fun _ => rfl⟩ hne
      · obtain ⟨i, k, b⟩ := a
        obtain ⟨i', k', b'⟩ := a'
        cases b <;> cases b'
        · exact absurd rfl hb
        · exact Fan.radial hm hl0 ha' ha
        · exact Fan.radial hm hl0 ha ha'
        · exact absurd rfl hb
    obtain ⟨i, b, rfl⟩ := key
    cases b
    · exact hrev _ (hp i)
    · exact hp i
  · intro d hd hs
    obtain ⟨e, rfl⟩ := (Fan.not_side_iff d).1 ((Fan.outer_iff hm d).2 hs)
    exact Option.some_ne_none _ hd

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} {F : RelatorFamily Θ}

lemma Cycle.three_le (c : F.Cycle) : 3 ≤ c.n := by
  obtain ⟨i, n, hn, x, h1, h2⟩ := c
  show 3 ≤ n
  match n, hn, x, h1, h2 with
  | 1, _, x, h1, _ => exact absurd (congrArg x (Subsingleton.elim (α := Fin 1) _ _)) (h1 0).ne
  | 2, _, x, _, h2 => exact absurd rfl (h2 0)
  | n + 3, _, _, _, _ => omega

lemma isPiece_symm {d : Θ.Dart} (h : F.IsPiece [d]) : F.IsPiece [d.symm] := by
  obtain ⟨-, -, ⟨⟨i, l⟩, h1, h2⟩, ⟨⟨i', l'⟩, h1', h2'⟩, hne⟩ := h
  obtain ⟨e, hl, he⟩ := map_eq_singleton_iff.1 h2
  obtain ⟨e', hl', he'⟩ := map_eq_singleton_iff.1 h2'
  dsimp only at e hl he e' hl' he'
  subst hl hl'
  refine ⟨by simp, isChain_singleton _, ⟨⟨i, [e.symm]⟩, isChain_singleton _, ?_⟩,
    ⟨⟨i', [e'.symm]⟩, isChain_singleton _, ?_⟩, fun h => hne ?_⟩
  · rw [← he]; rfl
  · rw [← he']; rfl
  · have h3 := congrArg Subtype.val h
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h3
    have h5 : e.symm = e'.symm := by simpa using eq_of_heq h4
    have h6 : e = e' := SimpleGraph.Dart.symm_involutive.injective h5
    subst h6; rfl

end RelatorFamily

theorem lemma_4_2 : Lemma_4_2.{u} := fun _ _ F =>
  ⟨TwoComplex.not_hasFan (fun c : F.Cycle => c.three_le) fun _ => RelatorFamily.isPiece_symm,
    fun C => TwoComplex.not_hasFan C.three_le fun _ => RelatorFamily.isPiece_symm⟩

end PropA
