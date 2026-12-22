import ChallengeSoft
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

/-! Ladder operators on the free module over occupation functions.
A hard-core site acts on the pairs `{2k, 2k+1}`, so its relations hold on the whole module. -/

noncomputable section

open scoped BigOperators TensorProduct

namespace Bec.Soft

variable {X : Type} [DecidableEq X]

/-- Operators on the free module over `A`, with one fixed ring structure. -/
def Op (A : Type) : Type := Module.End ℂ (A →₀ ℂ)

instance (A : Type) : Ring (Op A) := inferInstanceAs (Ring (Module.End ℂ (A →₀ ℂ)))
instance (A : Type) : Algebra ℂ (Op A) := inferInstanceAs (Algebra ℂ (Module.End ℂ (A →₀ ℂ)))

/-- The image of a basis vector. -/
def act {A : Type} (T : Op A) (q : A) : A →₀ ℂ :=
  (show (A →₀ ℂ) →ₗ[ℂ] (A →₀ ℂ) from T) (Finsupp.single q 1)

theorem op_ext {A : Type} {S T : Op A} (h : ∀ q, act S q = act T q) : S = T :=
  Finsupp.lhom_ext' fun q => LinearMap.ext_ring (h q)

theorem act_add {A : Type} (S T : Op A) (q : A) : act (S + T) q = act S q + act T q := rfl
theorem act_one {A : Type} (q : A) : act (1 : Op A) q = Finsupp.single q 1 := rfl
theorem act_zero {A : Type} (q : A) : act (0 : Op A) q = 0 := rfl

theorem act_mul_single {A : Type} {S T : Op A} {q r : A} {c : ℂ} (h : act T q = Finsupp.single r c) :
    act (S * T) q = c • act S r := by
  change (show (A →₀ ℂ) →ₗ[ℂ] (A →₀ ℂ) from S) (act T q) = _
  have hc : (Finsupp.single r c : A →₀ ℂ) = c • Finsupp.single r 1 := by simp
  rw [h, hc, map_smul]
  rfl

abbrev Occ (X : Type) : Type := X → ℕ
abbrev Op1 (X : Type) : Type := Op (Occ X)

/-- An operator that acts on the occupation of one site. -/
def loc (x : X) (g : ℕ → ℂ) (d : ℕ → ℕ) : Op1 X :=
  Finsupp.linearCombination ℂ fun q : Occ X => Finsupp.single (Function.update q x (d (q x))) (g (q x))

theorem loc_single (x : X) (g : ℕ → ℂ) (d : ℕ → ℕ) (q : Occ X) :
    act (loc x g d) q = Finsupp.single (Function.update q x (d (q x))) (g (q x)) := by
  change (Finsupp.linearCombination ℂ _) (Finsupp.single q 1) = _
  simp

theorem loc_mul (x : X) (g g' : ℕ → ℂ) (d d' : ℕ → ℕ) :
    loc x g d * loc x g' d' = loc x (fun n => g' n * g (d' n)) (d ∘ d') := by
  refine op_ext fun q => ?_
  rw [act_mul_single (loc_single x g' d' q), loc_single, loc_single]
  simp

theorem loc_comm {x y : X} (h : x ≠ y) (g g' : ℕ → ℂ) (d d' : ℕ → ℕ) :
    loc x g d * loc y g' d' = loc y g' d' * loc x g d := by
  refine op_ext fun q => ?_
  rw [act_mul_single (loc_single y g' d' q), act_mul_single (loc_single x g d q), loc_single,
    loc_single]
  simp only [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h,
    Finsupp.smul_single, smul_eq_mul, mul_comm]

theorem loc_congr (x : X) {g g' : ℕ → ℂ} {d d' : ℕ → ℕ} (hg : ∀ n, g n = g' n)
    (hd : ∀ n, g n ≠ 0 → d n = d' n) : loc x g d = loc x g' d' := by
  refine op_ext fun q => ?_
  rw [loc_single, loc_single, ← hg]
  by_cases h : g (q x) = 0
  · simp [h]
  · rw [hd _ h]

theorem loc_add (x : X) (g g' : ℕ → ℂ) (d : ℕ → ℕ) :
    loc x g d + loc x g' d = loc x (fun n => g n + g' n) d := by
  refine op_ext fun q => ?_
  rw [act_add, loc_single, loc_single, loc_single, Finsupp.single_add]

theorem loc_one (x : X) : loc x (fun _ => 1) id = 1 := by
  refine op_ext fun q => ?_
  rw [loc_single, act_one]
  simp

/-- Coefficients of the lowering and raising operators. -/
def lowC (h : Bool) (n : ℕ) : ℂ := if h then (if n % 2 = 1 then 1 else 0) else (Real.sqrt n : ℂ)
def raiC (h : Bool) (n : ℕ) : ℂ := if h then (if n % 2 = 0 then 1 else 0) else (Real.sqrt (n + 1 : ℕ) : ℂ)

variable (hard : X → Bool)

def low (x : X) : Op1 X := loc x (lowC (hard x)) fun n => n - 1
def rai (x : X) : Op1 X := loc x (raiC (hard x)) fun n => n + 1

theorem low_low (x y : X) : low hard x * low hard y = low hard y * low hard x := by
  by_cases h : x = y
  · rw [h]
  · exact loc_comm h _ _ _ _

theorem rai_rai (x y : X) : rai hard x * rai hard y = rai hard y * rai hard x := by
  by_cases h : x = y
  · rw [h]
  · exact loc_comm h _ _ _ _

theorem low_rai {x y : X} (h : x ≠ y) : low hard x * rai hard y = rai hard y * low hard x :=
  loc_comm h _ _ _ _

theorem sqrt_mul_self_cast (n : ℕ) : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = n := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp

theorem rai_low_eq (x : X) : rai hard x * low hard x =
    loc x (fun n => if hard x then (if n % 2 = 1 then 1 else 0) else (n : ℂ)) id := by
  rw [rai, low, loc_mul]
  cases hx : hard x
  · refine loc_congr x (fun n => ?_) fun n hn => ?_
    · rcases n with - | n
      · simp [lowC]
      · simpa [lowC, raiC] using sqrt_mul_self_cast (n + 1)
    · rcases n with - | n
      · simp [lowC] at hn
      · simp
  · refine loc_congr x (fun n => ?_) fun n hn => ?_
    · by_cases h : n % 2 = 1
      · have : (n - 1) % 2 = 0 := by omega
        simp [lowC, raiC, h, this]
      · simp [lowC, h]
    · by_cases h : n % 2 = 1
      · simp only [Function.comp_apply, id_eq]
        omega
      · simp [lowC, h] at hn

theorem low_rai_eq (x : X) : low hard x * rai hard x =
    loc x (fun n => if hard x then (if n % 2 = 0 then 1 else 0) else (n + 1 : ℂ)) id := by
  rw [rai, low, loc_mul]
  cases hx : hard x
  · refine loc_congr x (fun n => ?_) fun n _ => by simp
    simpa [lowC, raiC] using sqrt_mul_self_cast (n + 1)
  · refine loc_congr x (fun n => ?_) fun n _ => by simp
    by_cases h : n % 2 = 0
    · have : (n + 1) % 2 = 1 := by omega
      simp [lowC, raiC, h, this]
    · simp [raiC, h]

/-- The canonical relation at a soft site. -/
theorem ccr {x : X} (hx : hard x = false) :
    low hard x * rai hard x = rai hard x * low hard x + 1 := by
  rw [low_rai_eq, rai_low_eq, ← loc_one x, loc_add]
  exact loc_congr x (fun n => by simp [hx]) fun _ _ => rfl

/-- The relations at a hard-core site. -/
theorem car {x : X} (hx : hard x = true) :
    low hard x * rai hard x = 1 - rai hard x * low hard x := by
  refine eq_sub_of_add_eq ?_
  rw [low_rai_eq, rai_low_eq, ← loc_one x, loc_add]
  refine loc_congr x (fun n => ?_) fun _ _ => rfl
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [hx, h]

theorem low_sq {x : X} (hx : hard x = true) : low hard x * low hard x = 0 := by
  rw [low, loc_mul]
  refine op_ext fun q => ?_
  rw [loc_single, act_zero]
  have : lowC (hard x) (q x) * lowC (hard x) (q x - 1) = 0 := by
    by_cases h : q x % 2 = 1
    · have h' : ¬(q x - 1) % 2 = 1 := by omega
      simp only [lowC, hx, if_true, if_neg h', mul_zero]
    · simp only [lowC, hx, if_true, if_neg h, zero_mul]
  simp [this]

theorem rai_sq {x : X} (hx : hard x = true) : rai hard x * rai hard x = 0 := by
  rw [rai, loc_mul]
  refine op_ext fun q => ?_
  rw [loc_single, act_zero]
  have : raiC (hard x) (q x) * raiC (hard x) (q x + 1) = 0 := by
    by_cases h : q x % 2 = 0
    · have h' : ¬(q x + 1) % 2 = 0 := by omega
      simp only [raiC, hx, if_true, if_neg h', mul_zero]
    · simp only [raiC, hx, if_true, if_neg h, zero_mul]
  simp [this]

/-! ### Matrix entries -/

/-- The matrix element `⟨p, T q⟩`. -/
def ent {A : Type} (T : Op A) (p q : A) : ℂ := act T q p

theorem ent_add {A : Type} (S T : Op A) (p q : A) : ent (S + T) p q = ent S p q + ent T p q := rfl
theorem ent_smul {A : Type} (c : ℂ) (T : Op A) (p q : A) : ent (c • T) p q = c * ent T p q := rfl
theorem ent_zero {A : Type} (p q : A) : ent (0 : Op A) p q = 0 := rfl
theorem ent_sub {A : Type} (S T : Op A) (p q : A) : ent (S - T) p q = ent S p q - ent T p q := rfl
theorem ent_neg {A : Type} (T : Op A) (p q : A) : ent (-T) p q = -ent T p q := rfl

theorem ent_one {A : Type} [DecidableEq A] (p q : A) :
    ent (1 : Op A) p q = if p = q then 1 else 0 := by
  rw [ent, act_one, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem ent_sum {A ι : Type} (s : Finset ι) (T : ι → Op A) (p q : A) :
    ent (∑ i ∈ s, T i) p q = ∑ i ∈ s, ent (T i) p q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ent_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ent_add, ih]

/-- The product rule for entries: a sum over the support of the right factor. -/
theorem ent_mul {A : Type} (S T : Op A) (p q : A) :
    ent (S * T) p q = ∑ r ∈ (act T q).support, ent S p r * ent T r q := by
  let S' : (A →₀ ℂ) →ₗ[ℂ] (A →₀ ℂ) := S
  have h : act T q = ∑ r ∈ (act T q).support, ent T r q • Finsupp.single r (1 : ℂ) := by
    conv_lhs => rw [← Finsupp.sum_single (act T q)]
    exact Finset.sum_congr rfl fun r _ => by simp [ent]
  have h' : act (S * T) q = ∑ r ∈ (act T q).support, ent T r q • act S r := by
    change S' (act T q) = _
    conv_lhs => rw [h]
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => map_smul S' _ _
  rw [ent, h', Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl fun r _ => by
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl

theorem ent_ext {A : Type} {S T : Op A} (h : ∀ p q, ent S p q = ent T p q) : S = T :=
  op_ext fun q => Finsupp.ext fun p => h p q

theorem ent_loc [Fintype X] (x : X) (g : ℕ → ℂ) (d : ℕ → ℕ) (p q : Occ X) :
    ent (loc x g d) p q = if p = Function.update q x (d (q x)) then g (q x) else 0 := by
  rw [ent, loc_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-! ### Two copies -/

abbrev Occ2 (X : Type) : Type := Occ X × Occ X
abbrev Op2 (X : Type) : Type := Op (Occ2 X)

omit [DecidableEq X] in
/-- The product operator `S ⊗ T`. -/
def ten (S T : Op1 X) : Op2 X :=
  (finsuppTensorFinsupp' ℂ (Occ X) (Occ X)).conj (TensorProduct.map S T)

omit [DecidableEq X] in
theorem ten_mul (S T S' T' : Op1 X) : ten S T * ten S' T' = ten (S * S') (T * T') := by
  let a : Module.End ℂ (Occ X →₀ ℂ) := S
  let b : Module.End ℂ (Occ X →₀ ℂ) := T
  let a' : Module.End ℂ (Occ X →₀ ℂ) := S'
  let b' : Module.End ℂ (Occ X →₀ ℂ) := T'
  have h : TensorProduct.map (a * a') (b * b') = TensorProduct.map a b * TensorProduct.map a' b' :=
    TensorProduct.map_mul _ _ _ _
  change _ = (finsuppTensorFinsupp' ℂ (Occ X) (Occ X)).conj (TensorProduct.map (a * a') (b * b'))
  rw [h]
  exact (LinearEquiv.conj_comp _ _ _).symm

omit [DecidableEq X] in
theorem ten_one : ten (1 : Op1 X) 1 = 1 := by
  have h : TensorProduct.map (1 : Module.End ℂ (Occ X →₀ ℂ)) (1 : Module.End ℂ (Occ X →₀ ℂ)) = 1 :=
    TensorProduct.map_one
  change (finsuppTensorFinsupp' ℂ (Occ X) (Occ X)).conj (TensorProduct.map 1 1) = _
  rw [h]
  exact LinearEquiv.conj_id _

omit [DecidableEq X] in
theorem ent_ten (S T : Op1 X) (p q : Occ2 X) :
    ent (ten S T) p q = ent S p.1 q.1 * ent T p.2 q.2 := by
  change (finsuppTensorFinsupp' ℂ (Occ X) (Occ X)).conj (TensorProduct.map _ _)
    (Finsupp.single q 1) p = _
  rw [LinearEquiv.conj_apply_apply, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul,
    TensorProduct.map_tmul]
  exact finsuppTensorFinsupp'_apply_apply ℂ (Occ X) (Occ X) _ _ p.1 p.2

omit [DecidableEq X] in
theorem ten_add_left (S S' T : Op1 X) : ten (S + S') T = ten S T + ten S' T :=
  ent_ext fun p q => by simp only [ent_ten, ent_add, add_mul]

omit [DecidableEq X] in
theorem ten_add_right (S T T' : Op1 X) : ten S (T + T') = ten S T + ten S T' :=
  ent_ext fun p q => by simp only [ent_ten, ent_add, mul_add]

omit [DecidableEq X] in
theorem ten_sub_left (S S' T : Op1 X) : ten (S - S') T = ten S T - ten S' T :=
  ent_ext fun p q => by simp only [ent_ten, ent_sub, sub_mul]

omit [DecidableEq X] in
theorem ten_sub_right (S T T' : Op1 X) : ten S (T - T') = ten S T - ten S T' :=
  ent_ext fun p q => by simp only [ent_ten, ent_sub, mul_sub]

omit [DecidableEq X] in
theorem ten_zero_left (T : Op1 X) : ten 0 T = 0 :=
  ent_ext fun p q => by simp only [ent_ten, ent_zero, zero_mul]

omit [DecidableEq X] in
theorem ten_zero_right (T : Op1 X) : ten T 0 = 0 :=
  ent_ext fun p q => by simp only [ent_ten, ent_zero, mul_zero]

end Bec.Soft

#print axioms Bec.Soft.ccr
#print axioms Bec.Soft.car
#print axioms Bec.Soft.ent_ten
