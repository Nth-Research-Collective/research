import C01.Omega
set_option linter.all false

/-! # `Ω` embeds in the Cantor space

Countably many clopen sets separate the points of the letter space. Hence `Ω` embeds in `ℕ → Bool`. In
particular `Ω` is second countable. -/

open Filter Topology Set

noncomputable section

namespace C01

/-- Components, and components with one prescribed finite label. -/
abbrev LIdx : Type := (Bool × List (ℕ × ℕ)) × Option (ℕ × ℕ)

def wordSet : LIdx → Set Word
  | (s, none) => {w | w.1 = s}
  | (s, some (k, m)) => {w | w.1 = s ∧ ∃ h : k < w.1.2.length, w.2 ⟨k, h⟩ = (m : ℕ∞)}

lemma wordSet_eq (x : LIdx) : ∃ A : Set (Fin x.1.2.length → ℕ∞), IsClopen A ∧
    wordSet x = Sigma.mk (β := fun s : Bool × List (ℕ × ℕ) => Fin s.2.length → ℕ∞) x.1 '' A := by
  obtain ⟨s, _ | ⟨k, m⟩⟩ := x
  · refine ⟨univ, isClopen_univ, ?_⟩
    ext ⟨s', g⟩; simp only [wordSet, mem_setOf_eq, image_univ, mem_range]
    constructor
    · rintro rfl; exact ⟨g, rfl⟩
    · rintro ⟨y, hy⟩; exact (congrArg Sigma.fst hy).symm
  · refine ⟨{g | ∃ h : k < s.2.length, g ⟨k, h⟩ = (m : ℕ∞)}, ?_, ?_⟩
    · by_cases h : k < s.2.length
      · have h1 : IsClopen ({(m : ℕ∞)} : Set ℕ∞) := ⟨isClosed_singleton, ENat.isOpen_singleton (ENat.coe_ne_top m)⟩
        have : {g : Fin s.2.length → ℕ∞ | ∃ h : k < s.2.length, g ⟨k, h⟩ = (m : ℕ∞)} =
            (fun g : Fin s.2.length → ℕ∞ => g ⟨k, h⟩) ⁻¹' {(m : ℕ∞)} := by ext g; simp [h]
        rw [this]; exact h1.preimage (continuous_apply _)
      · have : {g : Fin s.2.length → ℕ∞ | ∃ h : k < s.2.length, g ⟨k, h⟩ = (m : ℕ∞)} = ∅ := by ext g; simp [h]
        rw [this]; exact isClopen_empty
    · ext ⟨s', g⟩; simp only [wordSet, mem_setOf_eq, mem_image]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨g, h, rfl⟩
      · rintro ⟨y, hy, h⟩; cases h; exact ⟨rfl, hy⟩

def letterSet (x : LIdx) : Set Letter := (fun w : Word => (w : Letter)) '' wordSet x

lemma isClopen_letterSet (x : LIdx) : IsClopen (letterSet x) := by
  obtain ⟨A, hA, h⟩ := wordSet_eq x
  constructor
  · refine IsCompact.isClosed ?_
    rw [letterSet, h]
    exact (hA.1.isCompact.image continuous_sigmaMk).image OnePoint.continuous_coe
  · refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    rw [h]; exact isOpenMap_sigmaMk _ hA.2

lemma letterSet_separates {a b : Letter} (h : ∀ x, a ∈ letterSet x ↔ b ∈ letterSet x) : a = b := by
  have hcoe : ∀ (w : Word) x, (w : Letter) ∈ letterSet x ↔ w ∈ wordSet x := fun w x => by
    simp [letterSet, OnePoint.coe_injective.eq_iff]
  have hinf : ∀ x, (OnePoint.infty : Letter) ∉ letterSet x := fun x => OnePoint.infty_notMem_image_coe
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ((h (w.1, none)).2 ((hcoe _ _).2 rfl)) (hinf _)
  | coe v =>
    induction b using OnePoint.rec with
    | infty => exact absurd ((h (v.1, none)).1 ((hcoe _ _).2 rfl)) (hinf _)
    | coe w =>
      simp only [hcoe] at h
      obtain ⟨s, f⟩ := v; obtain ⟨s', g⟩ := w
      obtain rfl : s = s' := ((h (s', none)).2 rfl)
      have : f = g := by
        funext k
        by_contra hk
        rcases eq_or_ne (f k) ⊤ with h1 | h1
        · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (fun h2 => hk (h1.trans h2.symm) : g k ≠ ⊤)
          obtain ⟨-, _, h3⟩ := (h (s, some (k, m))).2 ⟨rfl, k.2, hm.symm⟩
          exact hk (h3.trans hm)
        · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1
          obtain ⟨-, _, h3⟩ := (h (s, some (k, m))).1 ⟨rfl, k.2, hm.symm⟩
          exact hk (hm.symm.trans h3.symm)
      rw [this]

/-- `Ω` embeds in the Cantor space. -/
theorem exists_cantor_embedding : ∃ χ : Omega → ℕ → Bool, IsClosedEmbedding χ := by
  classical
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ+ × LIdx) := nonempty_equiv_of_countable
  let χ : Omega → ℕ → Bool := fun u n => (letterSet (e n).2).boolIndicator ((u : ℕ+ → Letter) (e n).1)
  have hc : Continuous χ := continuous_pi fun n =>
    ((continuous_boolIndicator_iff_isClopen _).2 (isClopen_letterSet _)).comp
      ((continuous_apply _).comp continuous_subtype_val)
  refine ⟨χ, hc.isClosedEmbedding fun u v huv => Subtype.ext (funext fun i => letterSet_separates fun x => ?_)⟩
  have h1 := congrFun huv (e.symm (i, x))
  simp only [χ, Equiv.apply_symm_apply] at h1
  rw [mem_iff_boolIndicator, mem_iff_boolIndicator, h1]

instance : SecondCountableTopology Omega := by
  obtain ⟨χ, hχ⟩ := exists_cantor_embedding
  exact hχ.isEmbedding.secondCountableTopology

instance : Nonempty Omega := ⟨pt .empty trivial⟩

/-- The empty code. -/
def emptyCode : Omega := pt .empty trivial

end C01
