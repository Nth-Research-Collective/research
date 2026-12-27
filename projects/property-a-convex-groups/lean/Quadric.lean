import QuadricGraph
import Geometry

/-!
# Quadric complexes

The square complex `SqCx` of a locally quadric complex, and Corollary 3.2.
-/

open Set Metric

universe u

namespace PropA

namespace TwoComplex

variable {V : Type u} (X : TwoComplex V)

/-- The same face, read from the next side. -/
def Reading.next {X : TwoComplex V} (c : X.Reading) : X.Reading :=
  ⟨c.1, if c.2.2 then c.2.1 + 1 else c.2.1 - 1, c.2.2⟩

lemma path_next (c : X.Reading) (i : ℕ) : X.path c.next i = X.path c (i + 1) := by
  obtain ⟨f, k, b⟩ := c
  cases b
  · show X.rev (X.bd f (k - 1 - (i : ZMod (X.len f)))) =
      X.rev (X.bd f (k - ((i + 1 : ℕ) : ZMod (X.len f))))
    congr 2; push_cast; ring
  · show X.bd f (k + 1 + (i : ZMod (X.len f))) = X.bd f (k + ((i + 1 : ℕ) : ZMod (X.len f)))
    congr 1; push_cast; ring

/-- The same face, read in the opposite direction from the side `n`. -/
def Reading.opp {X : TwoComplex V} (c : X.Reading) (n : ℕ) : X.Reading :=
  ⟨c.1, if c.2.2 then c.2.1 + n else c.2.1 - n, !c.2.2⟩

lemma path_opp (c : X.Reading) {n i : ℕ} (h : i ≤ n) :
    X.path (c.opp n) i = X.rev (X.path c (n - i)) := by
  obtain ⟨f, k, b⟩ := c
  cases b
  · show X.bd f (k - (n : ZMod (X.len f)) + (i : ZMod (X.len f))) =
      X.rev (X.rev (X.bd f (k - ((n - i : ℕ) : ZMod (X.len f)))))
    rw [X.rev_rev, Nat.cast_sub h]
    congr 1; ring
  · show X.rev (X.bd f (k + (n : ZMod (X.len f)) - (i : ZMod (X.len f)))) =
      X.rev (X.bd f (k + ((n - i : ℕ) : ZMod (X.len f))))
    rw [Nat.cast_sub h]
    congr 2; ring

lemma path_closed (c : X.Reading) (i : ℕ) : X.src (X.path c (i + 1)) = X.tgt (X.path c i) := by
  obtain ⟨f, k, b⟩ := c
  cases b
  · simp only [path, Bool.false_eq_true, ↓reduceIte, X.src_rev]
    rw [← X.src_rev (X.rev _), X.rev_rev]
    have := X.closed f (k - ((i + 1 : ℕ) : ZMod _))
    rw [← this]
    congr 2; push_cast; ring
  · simp only [path, ↓reduceIte]
    rw [← X.closed]
    congr 2; push_cast; ring

lemma path_add_len (c : X.Reading) (i : ℕ) : X.path c (i + X.len c.1) = X.path c i := by
  simp [path]

variable {X} (hX : X.IsLocallyQuadric)
include hX

lemma path_four (c : X.Reading) (i : ℕ) : X.path c (i + 4) = X.path c i := by
  rw [← hX.square c.1]; exact X.path_add_len c i

lemma path_ne_rev (c : X.Reading) (i : ℕ) : X.path c (i + 1) ≠ X.rev (X.path c i) := by
  obtain ⟨f, k, b⟩ := c
  cases b
  · simp only [path, Bool.false_eq_true, ↓reduceIte, X.rev_rev]
    intro h
    have := hX.immersed f (k - ((i + 1 : ℕ) : ZMod _))
    apply this
    rw [h]
    congr 1; push_cast; ring
  · simp only [path, ↓reduceIte]
    have := hX.immersed f (k + i)
    intro h
    apply this
    rw [← h]
    congr 1; push_cast; ring

/-- The square relation: a reading with sides `a`, `b` and the reverses of `d`, `c`. -/
def Rel (X : TwoComplex V) (a b c d : X.Dart) : Prop :=
  ∃ r : X.Reading, X.path r 0 = a ∧ X.path r 1 = b ∧ X.path r 2 = X.rev d ∧ X.path r 3 = X.rev c

omit hX in
lemma rev_inj {d e : X.Dart} (h : X.rev d = X.rev e) : d = e := by
  rw [← X.rev_rev d, h, X.rev_rev]

/-- The square complex of a locally quadric complex. -/
def sqCx : SqCx V X.Dart where
  src := X.src
  tgt := X.tgt
  rev := X.rev
  Q := X.Rel
  rev_rev := X.rev_rev
  src_rev := X.src_rev
  Q_src := by
    rintro _ _ c d ⟨r, rfl, rfl, h2, h3⟩
    have := X.path_closed r 3
    rw [path_four hX r 0, h3, ← X.src_rev, X.rev_rev] at this
    exact this.symm
  Q_mid := by
    rintro _ _ c d ⟨r, rfl, rfl, h2, h3⟩
    exact X.path_closed r 0
  Q_swap := by
    rintro _ _ c d ⟨r, rfl, rfl, h2, h3⟩
    refine ⟨r.opp 3, ?_, ?_, ?_, ?_⟩ <;> rw [X.path_opp r (by norm_num)]
    · rw [show 3 - 0 = 3 from rfl, h3, X.rev_rev]
    · rw [show 3 - 1 = 2 from rfl, h2, X.rev_rev]
  Q_rot := by
    rintro _ _ c d ⟨r, rfl, rfl, h2, h3⟩
    refine ⟨r.opp 4, ?_, ?_, ?_, ?_⟩ <;> rw [X.path_opp r (by norm_num)]
    · rw [show 4 - 0 = 0 + 4 from rfl, path_four hX]
    · rw [show 4 - 1 = 3 from rfl, h3, X.rev_rev]
    · rw [show 4 - 2 = 2 from rfl, h2]
  Q_ne := by
    rintro _ _ c d ⟨r, rfl, rfl, h2, h3⟩ e
    apply path_ne_rev hX r 3
    rw [path_four hX r 0, h3, X.rev_rev, e]
  Q_uniq := by
    rintro a b c d d' ⟨r, h0, h1, h2, h3⟩ ⟨r', h0', h1', h2', h3'⟩
    have := hX.fold r.next.next.next r'.next.next.next
      (by simp only [path_next]; rw [h3, h3'])
      (by simp only [path_next]; rw [path_four hX r 0, path_four hX r' 0, h0, h0'])
      (by simp only [path_next]; rw [path_four hX r 1, path_four hX r' 1, h1, h1'])
    have := congrArg (fun s => X.path s 3) this
    simp only [path_next] at this
    rw [path_four hX r 2, path_four hX r' 2, h2, h2'] at this
    exact rev_inj this
  rep2 := by
    rintro a b c d e f ⟨r, h0, h1, h2, h3⟩ ⟨r', h0', h1', h2', h3'⟩
    by_cases hdf : d = f
    · left
      have := congrArg (fun s => X.path s 3) (hX.fold r r' (h0.trans h0'.symm) (h1.trans h1'.symm)
        (by rw [h2, h2', hdf]))
      simp only [h3, h3'] at this
      exact ⟨rev_inj this, hdf⟩
    by_cases hce : c = e
    · left
      refine ⟨hce, ?_⟩
      have := hX.fold r.next.next.next r'.next.next.next
        (by simp only [path_next]; rw [h3, h3', hce])
        (by simp only [path_next]; rw [path_four hX r 0, path_four hX r' 0, h0, h0'])
        (by simp only [path_next]; rw [path_four hX r 1, path_four hX r' 1, h1, h1'])
      have := congrArg (fun s => X.path s 3) this
      simp only [path_next] at this
      rw [path_four hX r 2, path_four hX r' 2, h2, h2'] at this
      exact rev_inj this
    right
    obtain ⟨s, k0, k1, k2, k3⟩ := hX.two r r' (h0.trans h0'.symm) (h1.trans h1'.symm)
      (by rw [h2, h2']; exact fun h => hdf (rev_inj h))
      (by rw [h3, h3']; exact fun h => hce (rev_inj h))
    rw [h2] at k0
    rw [h3] at k1
    rw [h3', X.rev_rev] at k2
    rw [h2', X.rev_rev] at k3
    refine ⟨(s.opp 5), ?_, ?_, ?_, ?_⟩ <;> rw [X.path_opp s (by norm_num)]
    · rw [show 5 - 0 = 1 + 4 from rfl, path_four hX, k1, X.rev_rev]
    · rw [show 5 - 1 = 0 + 4 from rfl, path_four hX, k0, X.rev_rev]
    · rw [show 5 - 2 = 3 from rfl, k3]
    · rw [show 5 - 3 = 2 from rfl, k2]
  rep3 := by
    rintro e₀ e₁ e₂ p₀ p₁ p₂ q₀ q₁ q₂ ⟨r₀, a0, a1, a2, a3⟩ ⟨r₁, b0, b1, b2, b3⟩
      ⟨r₂, c0, c1, c2, c3⟩ n0 n1 n2
    -- the two forms of a square that has the diagonal `δ`
    have form1 : ∀ {s : X.Reading} {p q r t : X.Dart}, X.path s 0 = X.rev q → X.path s 1 = p →
        X.path s 2 = X.rev r → X.path s 3 = X.rev t → X.Rel r (X.rev p) (X.rev t) (X.rev q) := by
      intro s p q r t k0 k1 k2 k3
      refine ⟨s.opp 2, ?_, ?_, ?_, ?_⟩
      · rw [X.path_opp s (by norm_num), show 2 - 0 = 2 from rfl, k2, X.rev_rev]
      · rw [X.path_opp s (by norm_num), show 2 - 1 = 1 from rfl, k1]
      · rw [X.path_opp s (by norm_num), show 2 - 2 = 0 from rfl, k0]
      · have h := path_four hX (s.opp 2) 3
        have e1 : X.path (s.opp 2) 3 = X.path (s.opp 6) 3 := by
          have : s.opp 6 = s.opp 2 := by
            obtain ⟨f, k, b⟩ := s
            have hf := hX.square f
            have h4 : ((4 : ℕ) : ZMod (X.len f)) = 0 := by rw [← hf]; simp
            cases b
            · simp only [Reading.opp, Bool.false_eq_true, ↓reduceIte]
              rw [show ((6 : ℕ) : ZMod (X.len f)) = ((2 : ℕ) : ZMod (X.len f)) + ((4 : ℕ) : ZMod _)
                by push_cast; ring, h4, add_zero]
            · simp only [Reading.opp, ↓reduceIte]
              rw [show ((6 : ℕ) : ZMod (X.len f)) = ((2 : ℕ) : ZMod (X.len f)) + ((4 : ℕ) : ZMod _)
                by push_cast; ring, h4, add_zero]
          rw [this]
        rw [e1, X.path_opp s (by norm_num), show 6 - 3 = 3 from rfl, k3]
    have form2 : ∀ {s : X.Reading} {p q r t : X.Dart}, X.path s 0 = p → X.path s 1 = X.rev q →
        X.path s 2 = r → X.path s 3 = t → X.Rel p (X.rev q) (X.rev t) (X.rev r) := by
      intro s p q r t k0 k1 k2 k3
      exact ⟨s, k0, k1, by rw [k2, X.rev_rev], by rw [k3, X.rev_rev]⟩
    obtain ⟨j, δ, s, s', k0, k1, k2, k3, l0, l1, l2, l3⟩ := hX.three
      (![r₀, r₁, r₂] : Fin 3 → X.Reading) (by
        intro i
        fin_cases i
        · exact a3.trans (congrArg X.rev b0.symm)
        · exact b3.trans (congrArg X.rev c0.symm)
        · exact c3.trans (congrArg X.rev a0.symm)) (by
        intro i
        fin_cases i
        · show X.path r₁ 1 ≠ X.rev (X.path r₀ 2)
          rw [b1, a2, X.rev_rev]; exact n1
        · show X.path r₂ 1 ≠ X.rev (X.path r₁ 2)
          rw [c1, b2, X.rev_rev]; exact n2
        · show X.path r₀ 1 ≠ X.rev (X.path r₂ 2)
          rw [a1, c2, X.rev_rev]; exact n0)
    fin_cases j
    · exact Or.inr (Or.inr ⟨X.rev δ, form2 (l0.trans c1) (l1.trans c2) (l2.trans a1) l3,
        form1 (k0.trans a2) (k1.trans b1) (k2.trans b2) k3⟩)
    · exact Or.inl ⟨X.rev δ, form2 (l0.trans a1) (l1.trans a2) (l2.trans b1) l3,
        form1 (k0.trans b2) (k1.trans c1) (k2.trans c2) k3⟩
    · exact Or.inr (Or.inl ⟨X.rev δ, form2 (l0.trans b1) (l1.trans b2) (l2.trans c1) l3,
        form1 (k0.trans c2) (k1.trans a1) (k2.trans a2) k3⟩)

lemma isPathS_iff {v w : V} {l : List X.Dart} : IsPathS (sqCx hX) v l w ↔ X.IsPath v l w := by
  constructor
  · intro h
    induction h with
    | nil v => exact .nil v
    | cons _ ih => exact .cons ih
  · intro h
    induction h with
    | nil v => exact .nil v
    | cons _ ih => exact IsPathS.cons (X := sqCx hX) ih

lemma htyS_of_homotopic {v : V} {l l' : List X.Dart} (h : X.Homotopic v l l') :
    HtyS (sqCx hX) v l l' := by
  induction h with
  | refl v l => exact .refl v l
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cons _ ih => exact HtyS.cons (X := sqCx hX) ih
  | backtrack d l => exact HtyS.back (X := sqCx hX)
  | face c l =>
    have hb : X.boundary c = [X.path c 0, X.path c 1, X.path c 2, X.path c 3] := by
      unfold boundary; rw [hX.square c.1]; rfl
    rw [hb]
    have hq : (sqCx hX).Q (X.path c 0) (X.path c 1) (X.rev (X.path c 3)) (X.rev (X.path c 2)) :=
      ⟨c, rfl, rfl, (X.rev_rev _).symm, (X.rev_rev _).symm⟩
    have e1 : (sqCx hX).src (X.rev (X.path c 3)) = X.src (X.path c 0) := (sqCx hX).Q_src hq
    have e2 : (sqCx hX).tgt (X.rev (X.path c 3)) = (sqCx hX).src (X.rev (X.path c 2)) :=
      ((sqCx hX).Q_mid ((sqCx hX).Q_swap hq)).symm
    refine (HtyS.square hq).trans ?_
    have h1 : HtyS (sqCx hX) ((sqCx hX).tgt (X.rev (X.path c 3)))
        (X.rev (X.path c 2) :: X.path c 2 :: X.path c 3 :: l) (X.path c 3 :: l) := by
      rw [e2]
      have := HtyS.back (X := sqCx hX) (d := X.rev (X.path c 2)) (l := X.path c 3 :: l)
      rwa [show (sqCx hX).rev (X.rev (X.path c 2)) = X.path c 2 from X.rev_rev _] at this
    have h2 := HtyS.cons (X := sqCx hX) h1
    have h3 := HtyS.back (X := sqCx hX) (d := X.rev (X.path c 3)) (l := l)
    rw [show (sqCx hX).rev (X.rev (X.path c 3)) = X.path c 3 from X.rev_rev _] at h3
    rw [e1] at h2 h3
    exact h2.trans h3

omit hX in
lemma exists_path_of_walk {v w : V} (p : X.graph.Walk v w) : ∃ l, X.IsPath v l w := by
  induction p with
  | nil => exact ⟨[], .nil _⟩
  | cons h p ih =>
    obtain ⟨-, d, rfl, rfl⟩ := h
    obtain ⟨l, hl⟩ := ih
    exact ⟨d :: l, .cons hl⟩

end TwoComplex

/-- The 1-skeleton of a quadric complex has the properties that the descent needs. -/
theorem TwoComplex.IsQuadric.isQuadricLike {V : Type u} {X : TwoComplex V} (h : X.IsQuadric) :
    IsQuadricLike X.graph := by
  refine (sqCx h.2).isQuadricLike ⟨fun v w => ?_, fun v l hl => ?_⟩ h.1.1 fun v w => Iff.rfl
  · obtain ⟨p⟩ := h.1.1.preconnected v w
    obtain ⟨l, hl⟩ := exists_path_of_walk p
    exact ⟨l, (isPathS_iff h.2).2 hl⟩
  · exact htyS_of_homotopic h.2 (h.1.2 v l ((isPathS_iff h.2).1 hl))

theorem corollary_3_2 : Corollary_3_2.{u} :=
  ⟨fun _ _ _ hB h => spaceConclusion_of_radial le_rfl le_rfl h.radial hB,
    fun _ _ _ hB h => spaceConclusion_of_radial le_rfl le_rfl h.busemannConvex.radial hB,
    fun _ _ _ hB h => h.spaceConclusion hB,
    fun _ _ h hZ => h.graphConclusion (boundedDegree_of_ulf h.1.1 hZ),
    fun _ _ h hD => h.graphConclusion hD,
    fun _ _ h hD => (h.isHellyGraph hD).graphConclusion hD,
    fun _ _ h hD => h.isQuadricLike.graphConclusion h.1.1 hD⟩

end PropA
