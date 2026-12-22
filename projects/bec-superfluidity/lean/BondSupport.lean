import ProductFold
import PhaseBound

/-! Each off-diagonal hopping entry has a unique directed bond and channel. -/

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Bec.BondSupport

open LocalFold ProductFold

def ladder (s : Bool) : Rung := if s then sLadder else cLadder
def height : Fin 4 → ℕ := ![0, 1, 1, 2]

theorem ladder_height (s : Bool) (i j : Fin 4) (h : ladder s i j ≠ 0) :
    height j = height i + 1 := by
  cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [ladder, cLadder, sLadder] at h <;> rfl

theorem amEntry (s : Bool) (i j : Fin 4) : ladder s i j = 0 ∨ ladder s i j = 1 := by
  cases s
  · exact (ladder_entries i j).1
  · exact (ladder_entries i j).2.1

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Tag (X : Type) := Bool × X × X

def bond (t : Tag X) : Op X :=
  if t.2.1 = t.2.2 then 0 else atBond t.2.1 t.2.2 ((ladder t.1)ᴴ ⊗ₖ ladder t.1)

theorem bond_entries (t : Tag X) (p q : Spin X) : bond t p q = 0 ∨ bond t p q = 1 := by
  rcases t with ⟨s, x, y⟩
  classical
  by_cases h : x = y
  · simp [bond, h]
  have hh : bond (s, x, y) p q = (star (ladder s (q x) (p x)) * ladder s (p y) (q y)) *
      (if ∀ z ∈ (Finset.univ.erase x).erase y, p z = q z then 1 else 0) := by
    simp [bond, h, atBond, Matrix.conjTranspose_apply, Matrix.one_apply, Finset.prod_ite_zero]
  rw [hh]
  rcases amEntry s (q x) (p x) with a | a <;>
    rcases amEntry s (p y) (q y) with b | b <;>
      split_ifs <;> simp [a, b]

theorem bond_support (t : Tag X) (p q : Spin X) (h : bond t p q ≠ 0) :
    t.2.1 ≠ t.2.2 ∧ height (p t.2.1) = height (q t.2.1) + 1 ∧
    height (q t.2.2) = height (p t.2.2) + 1 ∧
    (∀ z, z ≠ t.2.1 → z ≠ t.2.2 → p z = q z) := by
  rcases t with ⟨s, x, y⟩
  have hxy : x ≠ y := by
    intro he
    apply h
    simp [bond, he]
  have h' : (star (ladder s (q x) (p x)) * ladder s (p y) (q y)) *
      (∏ z ∈ (Finset.univ.erase x).erase y, (1 : Rung) (p z) (q z)) ≠ 0 := by
    simpa [bond, hxy, atBond, Matrix.conjTranspose_apply] using h
  have hx : ladder s (q x) (p x) ≠ 0 := by
    intro he
    apply h'
    simp [he]
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul h')
  refine ⟨hxy, ladder_height _ _ _ hx, ladder_height _ _ _ hy, fun z hzx hzy => ?_⟩
  have hm : z ∈ (Finset.univ.erase x).erase y := by simp [hzx, hzy]
  by_contra hne
  apply h'
  rw [Finset.prod_eq_zero (f := fun z => (1 : Rung) (p z) (q z)) hm
    (Matrix.one_apply_ne hne), mul_zero]

theorem bond_diag (t : Tag X) (p : Spin X) : bond t p p = 0 := by
  by_contra hn
  have h := (bond_support t p p hn).2.1
  omega

theorem bond_tag_unique (t u : Tag X) (p q : Spin X)
    (ht : bond t p q ≠ 0) (hu : bond u p q ≠ 0) : t = u := by
  rcases t with ⟨s, x, y⟩
  rcases u with ⟨r, v, w⟩
  obtain ⟨hxy, hx, hy, _⟩ := bond_support (s, x, y) p q ht
  obtain ⟨hvw, hv, hw, hstay⟩ := bond_support (r, v, w) p q hu
  change height (p x) = height (q x) + 1 at hx
  change height (q y) = height (p y) + 1 at hy
  change height (p v) = height (q v) + 1 at hv
  change height (q w) = height (p w) + 1 at hw
  have hxv : x = v := by
    by_contra hne
    by_cases he : x = w
    · subst w
      omega
    · rw [hstay x hne he] at hx
      omega
  subst v
  have hyw : y = w := by
    by_contra hne
    rw [hstay y (Ne.symm hxy) hne] at hy
    omega
  subst w
  have hs : s = r := by
    by_contra hne
    have hts : ((ladder s)ᴴ ⊗ₖ ladder s) (p x, p y) (q x, q y) ≠ 0 := by
      apply left_ne_zero_of_mul
      simpa [bond, hxy, atBond] using ht
    have htr : ((ladder r)ᴴ ⊗ₖ ladder r) (p x, p y) (q x, q y) ≠ 0 := by
      apply left_ne_zero_of_mul
      simpa [bond, hxy, atBond] using hu
    cases s <;> cases r <;> simp only [Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
      not_true_eq_false, ladder, if_false, if_true] at hne hts htr
    · exact (mul_ne_zero hts htr) (hop_channels_disjoint _ _)
    · exact (mul_ne_zero htr hts) (hop_channels_disjoint _ _)
  subst r
  rfl

#print axioms bond_entries
#print axioms bond_diag
#print axioms bond_tag_unique

def entryPhase (θ : Tag X → Spin X → Spin X → ℝ) (p q : Spin X) : ℝ :=
  if h : ∃ t, bond t p q ≠ 0 then θ h.choose p q else 0

theorem entryPhase_diag (θ : Tag X → Spin X → Spin X → ℝ) (p : Spin X) :
    entryPhase θ p p = 0 := by
  simp [entryPhase, bond_diag]

theorem entryPhase_eq (θ : Tag X → Spin X → Spin X → ℝ) (t : Tag X) (p q : Spin X)
    (h : bond t p q ≠ 0) : entryPhase θ p q = θ t p q := by
  have he : ∃ u, bond u p q ≠ 0 := ⟨t, h⟩
  rw [entryPhase, dif_pos he, bond_tag_unique _ _ p q he.choose_spec h]

def generator (d : Spin X → ℝ) (w : Tag X → ℝ) : Matrix (Spin X) (Spin X) ℝ :=
  fun p q => (if p = q then d p else 0) + ∑ t, w t * (bond t p q).re

def taggedTwist (d : Spin X → ℝ) (w : Tag X → ℝ) (θ : Tag X → Spin X → Spin X → ℝ) : Op X :=
  fun p q => (if p = q then (d p : ℂ) else 0) +
    ∑ t, (w t : ℂ) * bond t p q * Complex.exp ((θ t p q : ℂ) * Complex.I)

theorem taggedTwist_eq_phaseTwist (d : Spin X → ℝ) (w : Tag X → ℝ)
    (θ : Tag X → Spin X → Spin X → ℝ) :
    taggedTwist d w θ = phaseTwist (generator d w) (entryPhase θ) := by
  ext p q
  unfold taggedTwist phaseTwist generator
  push_cast
  rw [add_mul, Finset.sum_mul]
  congr 1
  · by_cases h : p = q
    · subst q
      simp [entryPhase_diag]
    · simp [h]
  · apply Finset.sum_congr rfl
    intro t _
    rcases bond_entries t p q with h | h
    · simp [h]
    · have hn : bond t p q ≠ 0 := by simp [h]
      simp [h, entryPhase_eq θ t p q hn]

open scoped Matrix.Norms.Operator in
theorem taggedTwist_trace_le (d : Spin X → ℝ) (w : Tag X → ℝ) (hw : ∀ t, 0 ≤ w t)
    (θ : Tag X → Spin X → Spin X → ℝ) :
    (Matrix.trace (NormedSpace.exp (taggedTwist d w θ))).re ≤
      Matrix.trace (NormedSpace.exp (generator d w)) := by
  rw [taggedTwist_eq_phaseTwist]
  apply re_trace_exp_phaseTwist_le
  · exact entryPhase_diag θ
  · intro p q hpq
    simp only [generator, if_neg hpq, zero_add]
    apply Finset.sum_nonneg
    intro t _
    rcases bond_entries t p q with h | h <;> simp [h, hw t]

#print axioms taggedTwist_eq_phaseTwist
#print axioms taggedTwist_trace_le

end Bec.BondSupport
