import SoftPhase
import SecondVar

/-! Signs, supports and phases of the folded bonds. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### Signs -/

def Pos {A : Type} (T : Op A) : Prop := ∀ p q, 0 ≤ ent T p q

theorem Pos.mul {A : Type} {S T : Op A} (hS : Pos S) (hT : Pos T) : Pos (S * T) := fun p q => by
  rw [ent_mul]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hS p r) (hT r q)

theorem Pos.add {A : Type} {S T : Op A} (hS : Pos S) (hT : Pos T) : Pos (S + T) := fun p q => by
  rw [ent_add]
  exact add_nonneg (hS p q) (hT p q)

theorem Pos.zero {A : Type} : Pos (0 : Op A) := fun _ _ => le_rfl

omit [Fintype X] [DecidableEq X] in
theorem Pos.ten {S T : Op1 X} (hS : Pos S) (hT : Pos T) : Pos (ten S T) := fun p q => by
  rw [ent_ten]
  exact mul_nonneg (hS _ _) (hT _ _)

theorem Pos.low (x : X) : Pos (low hard x) := ent_low_nonneg x
theorem Pos.rai (x : X) : Pos (rai hard x) := fun p q => by rw [ent_rai]; exact ent_low_nonneg x q p
theorem Pos.nu (x : X) : Pos (nu hard x) := (Pos.rai x).mul (Pos.low x)
theorem Pos.one : Pos (1 : Op1 X) := fun p q => by rw [ent_one]; split_ifs <;> simp

theorem Pos.one_sub {x : X} (hx : hard x = true) : Pos (1 - Soft.nu hard x) := fun p q => by
  rw [ent_one_sub_nu]
  split_ifs <;> simp

theorem C_pos (x : X) : Pos (C hard x) := by
  unfold C A0 B1
  split_ifs with hx
  · exact ((Pos.low x).ten (Pos.one_sub hx)).add ((Pos.nu x).ten (Pos.low x))
  · exact ((Pos.low x).ten Pos.one).add Pos.zero

theorem S_pos (x : X) : Pos (S hard x) := by
  unfold S A1 B0
  split_ifs with hx
  · exact ((Pos.one_sub hx).ten (Pos.low x)).add ((Pos.low x).ten (Pos.nu x))
  · exact (Pos.one.ten (Pos.low x)).add Pos.zero

theorem Cd_pos (x : X) : Pos (Cd hard x) := by
  unfold Cd
  split_ifs with hx
  · exact ((Pos.rai x).ten (Pos.one_sub hx)).add ((Pos.nu x).ten (Pos.rai x))
  · exact (Pos.rai x).ten Pos.one

theorem Sd_pos (x : X) : Pos (Sd hard x) := by
  unfold Sd
  split_ifs with hx
  · exact ((Pos.one_sub hx).ten (Pos.rai x)).add ((Pos.rai x).ten (Pos.nu x))
  · exact Pos.one.ten (Pos.rai x)

/-! ### Supports -/

/-- Two-copy occupation of one site. -/
def tot (p : Occ2 X) (x : X) : ℕ := p.1 x + p.2 x

theorem C_local {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (C hard x) p q ≠ 0) :
    Off x p q ∧ CMove (hard x) (p.1 x) (p.2 x) (q.1 x) (q.2 x) := by
  by_cases h₁ : ent (A0 hard x) p q = 0
  · have h₂ : ent (B1 hard x) p q ≠ 0 := fun h₂ => h (by rw [C, ent_add, h₁, h₂, add_zero])
    obtain ⟨a, hx, b, c, d, e⟩ := B1_local hq h₂
    refine ⟨a, ?_⟩
    rw [CMove, if_pos hx]
    exact Or.inr ⟨b, c, d, e⟩
  · obtain ⟨a, b⟩ := A0_local hq h₁
    refine ⟨a, ?_⟩
    unfold CMove
    split_ifs at b ⊢
    · exact Or.inl b
    · exact b

theorem S_local {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (S hard x) p q ≠ 0) :
    Off x p q ∧ SMove (hard x) (p.1 x) (p.2 x) (q.1 x) (q.2 x) := by
  by_cases h₁ : ent (A1 hard x) p q = 0
  · have h₂ : ent (B0 hard x) p q ≠ 0 := fun h₂ => h (by rw [S, ent_add, h₁, h₂, add_zero])
    obtain ⟨a, hx, b, c, d, e⟩ := B0_local hq h₂
    refine ⟨a, ?_⟩
    rw [SMove, if_pos hx]
    exact Or.inr ⟨b, c, d, e⟩
  · obtain ⟨a, b⟩ := A1_local hq h₁
    refine ⟨a, ?_⟩
    unfold SMove
    split_ifs at b ⊢
    · exact Or.inl b
    · exact b

theorem CMove.total {h : Bool} {a b c d : ℕ} (m : CMove h a b c d) : a + b + 1 = c + d := by
  unfold CMove at m
  split_ifs at m <;> omega
theorem SMove.total {h : Bool} {a b c d : ℕ} (m : SMove h a b c d) : a + b + 1 = c + d := by
  unfold SMove at m
  split_ifs at m <;> omega
theorem moves_disjoint {h : Bool} {a b c d : ℕ} (m : CMove h a b c d) (m' : SMove h a b c d) :
    False := by
  unfold CMove at m
  unfold SMove at m'
  split_ifs at m m' <;> omega

/-- The site totals change by one hop from `y` to `x`. -/
def Hop (x y : X) (p q : Occ2 X) : Prop :=
  tot p x = tot q x + 1 ∧ tot p y + 1 = tot q y ∧ ∀ z, z ≠ x → z ≠ y → tot p z = tot q z

variable (hard) in
def TC (x y : X) (p q : Occ2 X) : Prop :=
  Hop x y p q ∧ CMove (hard y) (p.1 y) (p.2 y) (q.1 y) (q.2 y)
variable (hard) in
def TS (x y : X) (p q : Occ2 X) : Prop :=
  Hop x y p q ∧ SMove (hard y) (p.1 y) (p.2 y) (q.1 y) (q.2 y)

theorem Hop.unique {x y x' y' : X} {p q : Occ2 X} (h : Hop x y p q) (h' : Hop x' y' p q) :
    x = x' ∧ y = y' := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  constructor
  · by_contra hne
    by_cases e : x = y'
    · subst e; omega
    · have := c' x hne e; omega
  · by_contra hne
    by_cases e : y = x'
    · subst e; omega
    · have := c' y e hne; omega

omit [Fintype X] in
theorem hop_of_moves {x y : X} (hxy : x ≠ y) {p q r : Occ2 X} (h₁ : Off y r q) (h₂ : Off x r p)
    (t₁ : r.1 y + r.2 y + 1 = q.1 y + q.2 y) (t₂ : r.1 x + r.2 x + 1 = p.1 x + p.2 x) :
    Hop x y p q := by
  obtain ⟨a, b⟩ := h₁ x hxy
  obtain ⟨c, d⟩ := h₂ y hxy.symm
  refine ⟨by unfold tot; omega, by unfold tot; omega, fun z hx hy => ?_⟩
  obtain ⟨e, f⟩ := h₁ z hy
  obtain ⟨g, i⟩ := h₂ z hx
  unfold tot
  omega

theorem bond_C {x y : X} (hxy : x ≠ y) {p q : Occ2 X} (hp : good hard p) (hq : good hard q)
    (h : ent (Cd hard x * C hard y) p q ≠ 0) : TC hard x y p q := by
  obtain ⟨r, h₁, h₂⟩ := exists_mid h
  obtain ⟨a, b⟩ := C_local hq h₂
  rw [Cd_adj] at h₁
  obtain ⟨c, d⟩ := C_local hp (star_ne_zero.mp h₁)
  refine ⟨hop_of_moves hxy a c b.total d.total, ?_⟩
  obtain ⟨e, f⟩ := c y hxy.symm
  rwa [← e, ← f]

theorem bond_S {x y : X} (hxy : x ≠ y) {p q : Occ2 X} (hp : good hard p) (hq : good hard q)
    (h : ent (Sd hard x * S hard y) p q ≠ 0) : TS hard x y p q := by
  obtain ⟨r, h₁, h₂⟩ := exists_mid h
  obtain ⟨a, b⟩ := S_local hq h₂
  rw [Sd_adj] at h₁
  obtain ⟨c, d⟩ := S_local hp (star_ne_zero.mp h₁)
  refine ⟨hop_of_moves hxy a c b.total d.total, ?_⟩
  obtain ⟨e, f⟩ := c y hxy.symm
  rwa [← e, ← f]

/-! ### The phase of a transition -/

open Classical in
variable (hard) in
/-- The bond phase of a folded transition: `α` on the first mode and `γ` on the second. -/
def ang (α γ : X → X → Occ2 X → Occ2 X → ℝ) (p q : Occ2 X) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else
    (if TC hard x y p q then α x y p q else 0) + (if TS hard x y p q then γ x y p q else 0)

open Classical in
theorem ang_hop {α γ : X → X → Occ2 X → Occ2 X → ℝ} {x y : X} (hxy : x ≠ y) {p q : Occ2 X}
    (h : Hop x y p q) : ang hard α γ p q = (if TC hard x y p q then α x y p q else 0) +
      (if TS hard x y p q then γ x y p q else 0) := by
  have hz (x' y' : X) (hne : ¬(x = x' ∧ y = y')) : (if x' = y' then 0 else
      (if TC hard x' y' p q then α x' y' p q else 0) +
        (if TS hard x' y' p q then γ x' y' p q else 0)) = 0 := by
    have h₁ : ¬TC hard x' y' p q := fun e => hne (h.unique e.1)
    have h₂ : ¬TS hard x' y' p q := fun e => hne (h.unique e.1)
    rw [if_neg h₁, if_neg h₂, add_zero, ite_self]
  have h₁ : ang hard α γ p q = ∑ y', if x = y' then 0 else
      (if TC hard x y' p q then α x y' p q else 0) +
        (if TS hard x y' p q then γ x y' p q else 0) :=
    Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun y' _ =>
      hz x' y' fun e => hx' e.1.symm) fun hn => absurd (Finset.mem_univ x) hn
  have h₂ := Finset.sum_eq_single (s := Finset.univ) (f := fun y' => if x = y' then 0 else
      (if TC hard x y' p q then α x y' p q else 0) +
        (if TS hard x y' p q then γ x y' p q else 0)) y
    (fun y' _ hy' => hz x y' fun e => hy' e.2.symm) fun hn => absurd (Finset.mem_univ y) hn
  rw [h₁, h₂, if_neg hxy]

theorem ang_C {α γ : X → X → Occ2 X → Occ2 X → ℝ} {x y : X} (hxy : x ≠ y) {p q : Occ2 X}
    (h : TC hard x y p q) : ang hard α γ p q = α x y p q := by
  classical
  have hn : ¬TS hard x y p q := fun h' => moves_disjoint h.2 h'.2
  rw [ang_hop hxy h.1, if_pos h, if_neg hn, add_zero]

theorem ang_S {α γ : X → X → Occ2 X → Occ2 X → ℝ} {x y : X} (hxy : x ≠ y) {p q : Occ2 X}
    (h : TS hard x y p q) : ang hard α γ p q = γ x y p q := by
  classical
  have hn : ¬TC hard x y p q := fun h' => moves_disjoint h'.2 h.2
  rw [ang_hop hxy h.1, if_neg hn, if_pos h, zero_add]

theorem ang_same {α γ : X → X → Occ2 X → Occ2 X → ℝ} {p q : Occ2 X}
    (h : ∀ z, tot p z = tot q z) : ang hard α γ p q = 0 := by
  unfold ang
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with e e₁ e₂ e₂
  · rfl
  all_goals first
    | (have := e₁.1.1; have := h x; omega)
    | (have := e₂.1.1; have := h x; omega)
    | simp

end Bec.Soft

#print axioms Bec.Soft.ang_C
#print axioms Bec.Soft.bond_S
