import SoftDeriv
import SoftFold
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Factorization of two-copy traces into one-copy traces. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Kronecker
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### Exponential of a Kronecker sum -/

theorem exp_kron_sum {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    NormedSpace.exp (B ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ B) =
      NormedSpace.exp B ⊗ₖ NormedSpace.exp B := by
  have hc : Commute (B ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ B) := by
    change _ * _ = _ * _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have p₁ (k : ℕ) : (B ⊗ₖ (1 : Matrix n n ℂ)) ^ k = (B ^ k) ⊗ₖ (1 : Matrix n n ℂ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, Matrix.mul_one]
  have p₂ (k : ℕ) : ((1 : Matrix n n ℂ) ⊗ₖ B) ^ k = (1 : Matrix n n ℂ) ⊗ₖ (B ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, Matrix.mul_one]
  have e₁ : NormedSpace.exp (B ⊗ₖ (1 : Matrix n n ℂ)) = NormedSpace.exp B ⊗ₖ (1 : Matrix n n ℂ) := by
    ext p q
    refine (Cone.exp_entry_hasSum _ p q).unique ?_
    rw [Matrix.kroneckerMap_apply]
    refine ((Cone.exp_entry_hasSum B p.1 q.1).mul_right _).congr_fun fun k => ?_
    rw [p₁, Matrix.kroneckerMap_apply]
    ring
  have e₂ : NormedSpace.exp ((1 : Matrix n n ℂ) ⊗ₖ B) = (1 : Matrix n n ℂ) ⊗ₖ NormedSpace.exp B := by
    ext p q
    refine (Cone.exp_entry_hasSum _ p q).unique ?_
    rw [Matrix.kroneckerMap_apply]
    refine ((Cone.exp_entry_hasSum B p.2 q.2).mul_left _).congr_fun fun k => ?_
    rw [p₂, Matrix.kroneckerMap_apply]
    ring
  rw [Matrix.exp_add_of_commute _ _ hc, e₁, e₂, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-! ### Kernels that preserve the particle number -/

def NP (T : Config hard → Config hard → ℂ) : Prop := ∀ p q, T p q ≠ 0 → number p = number q

/-- A family of sector matrices as one kernel. -/
def lift (κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ) (p q : Config hard) : ℂ :=
  if h : number p = number q then κ (number q) ⟨p, h⟩ ⟨q, rfl⟩ else 0

omit [DecidableEq X] in
theorem lift_sector (κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ) {N : ℕ}
    (p q : Sector hard N) : lift κ p.1 q.1 = κ N p q := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  subst hq
  simp [lift, hp]

omit [DecidableEq X] in
theorem lift_ne {κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ} {p q : Config hard}
    (h : lift κ p q ≠ 0) : number p = number q := by
  unfold lift at h
  split_ifs at h with e
  · exact e
  · exact absurd rfl h

/-- Configurations with at most `M` particles. -/
abbrev Low (hard : X → Bool) (M : ℕ) : Type := {n : Config hard // number n ≤ M}

instance (M : ℕ) : Fintype (Low hard M) :=
  Fintype.ofInjective (fun (n : Low hard M) (x : X) =>
    (⟨n.1.1 x, Nat.lt_succ_of_le ((le_number n.1 x).trans n.2)⟩ : Fin (M + 1))) (by
      intro p q h
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact congrArg Fin.val (congrFun h x))

def big (T : Config hard → Config hard → ℂ) (M : ℕ) : Matrix (Low hard M) (Low hard M) ℂ :=
  fun p q => T p.1 q.1

theorem exp_big {T : Config hard → Config hard → ℂ} (hT : NP T) (M : ℕ) (p q : Low hard M) :
    NormedSpace.exp (big T M) p q = lift (fun N => NormedSpace.exp (block T N)) p.1 q.1 := by
  let N := number q.1
  let Y : Matrix (Low hard M) (Sector hard N) ℂ := fun i j => if i.1 = j.1 then 1 else 0
  have h : Y * block T N = big T M * Y := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hj : number j.1 ≤ M := j.2.le.trans q.2
    have r : ∑ l, big T M i l * Y l j = T i.1 j.1 := by
      rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp [Y, big]
      · intro l _ hl
        have : l.1 ≠ j.1 := fun e => hl (Subtype.ext e)
        simp [Y, this]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [r]
    by_cases hi : number i.1 = N
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [Y, block]
      · intro l _ hl
        have : i.1 ≠ l.1 := fun e => hl (Subtype.ext e.symm)
        simp [Y, this]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · have h0 : T i.1 j.1 = 0 := by
        by_contra hne
        exact hi ((hT _ _ hne).trans j.2)
      rw [h0]
      refine Finset.sum_eq_zero fun l _ => ?_
      have : i.1 ≠ l.1 := fun e => hi (by rw [e]; exact l.2)
      simp [Y, this]
  have e := congrFun (congrFun (exp_intertwine h) p) ⟨q.1, rfl⟩
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  have r : ∑ l, NormedSpace.exp (big T M) p l * Y l ⟨q.1, rfl⟩ = NormedSpace.exp (big T M) p q := by
    rw [Finset.sum_eq_single q]
    · simp [Y]
    · intro l _ hl
      have : l.1 ≠ q.1 := fun e => hl (Subtype.ext e)
      simp [Y, this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [r] at e
  rw [← e, lift]
  split_ifs with hp
  · rw [Finset.sum_eq_single ⟨p.1, hp⟩]
    · simp only [Y, if_true, one_mul]
      rfl
    · intro l _ hl
      have : p.1 ≠ l.1 := fun e => hl (Subtype.ext e.symm)
      simp [Y, this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun l _ => ?_
    have : p.1 ≠ l.1 := fun e => hp (by rw [e]; exact l.2)
    simp [Y, this]

/-- The two-copy exponential is a product of one-copy exponentials. -/
theorem exp_double {T : Config hard → Config hard → ℂ} (hT : NP T) (M : ℕ) (p q : Sector₂ hard M) :
    NormedSpace.exp (block₂ (double T) M) p q =
      lift (fun N => NormedSpace.exp (block T N)) p.1.1 q.1.1 *
        lift (fun N => NormedSpace.exp (block T N)) p.1.2 q.1.2 := by
  let ι : Sector₂ hard M → Low hard M × Low hard M := fun j =>
    (⟨j.1.1, (Nat.le_add_right _ _).trans j.2.le⟩, ⟨j.1.2, (Nat.le_add_left _ _).trans j.2.le⟩)
  have hι (i : Low hard M × Low hard M) (j : Sector₂ hard M) :
      i = ι j ↔ i.1.1 = j.1.1 ∧ i.2.1 = j.1.2 := by
    rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  let Y : Matrix (Low hard M × Low hard M) (Sector₂ hard M) ℂ := fun i j => if i = ι j then 1 else 0
  let B : Matrix (Low hard M × Low hard M) (Low hard M × Low hard M) ℂ :=
    big T M ⊗ₖ (1 : Matrix (Low hard M) (Low hard M) ℂ) + (1 : Matrix (Low hard M) (Low hard M) ℂ) ⊗ₖ big T M
  have hB (i : Low hard M × Low hard M) (j : Sector₂ hard M) :
      B i (ι j) = double T (i.1.1, i.2.1) j.1 := by
    simp only [B, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, double, big, ι,
      Subtype.ext_iff]
  have h : Y * block₂ (double T) M = B * Y := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have r : ∑ l, B i l * Y l j = B i (ι j) := by
      rw [Finset.sum_eq_single (ι j)]
      · simp [Y]
      · intro l _ hl; simp [Y, hl]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [r, hB]
    by_cases hi : number i.1.1 + number i.2.1 = M
    · let i' : Sector₂ hard M := ⟨(i.1.1, i.2.1), hi⟩
      have e : i = ι i' := (hι i i').mpr ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single i']
      · simp only [Y, if_pos e, one_mul]
        rfl
      · intro l _ hl
        have : i ≠ ι l := fun e' => hl (by
          obtain ⟨a, b⟩ := (hι i l).mp e'
          exact Subtype.ext (Prod.ext a.symm b.symm))
        simp [Y, this]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · have h0 : double T (i.1.1, i.2.1) j.1 = 0 := by
        by_contra hne
        apply hi
        refine Eq.trans ?_ j.2
        unfold double at hne
        by_cases a : T i.1.1 j.1.1 * (if i.2.1 = j.1.2 then 1 else 0) = 0
        · have hne' : (if i.1.1 = j.1.1 then 1 else 0) * T i.2.1 j.1.2 ≠ 0 := by
            simpa [a] using hne
          have e₁ : i.1.1 = j.1.1 := by
            by_contra hc; simp [hc] at hne'
          rw [e₁, hT _ _ (right_ne_zero_of_mul hne')]
        · have e₁ : i.2.1 = j.1.2 := by
            by_contra hc; simp [hc] at a
          rw [e₁, hT _ _ (left_ne_zero_of_mul a)]
      rw [h0]
      refine Finset.sum_eq_zero fun l _ => ?_
      have : i ≠ ι l := fun e' => hi (by
        obtain ⟨a, b⟩ := (hι i l).mp e'
        rw [a, b]
        exact l.2)
      simp [Y, this]
  have e := congrFun (congrFun (exp_intertwine h) (ι p)) q
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single p, Finset.sum_eq_single (ι q)] at e
  · have hy (j : Sector₂ hard M) : Y (ι j) j = 1 := if_pos rfl
    rw [hy, hy, one_mul, mul_one] at e
    rw [e, exp_kron_sum, Matrix.kroneckerMap_apply, exp_big hT, exp_big hT]
  · intro l _ hl; simp [Y, hl]
  · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro l _ hl
    have : ι p ≠ ι l := fun e' => hl (by
      obtain ⟨a, b⟩ := (hι (ι p) l).mp e'
      exact Subtype.ext (Prod.ext a.symm b.symm))
    simp [Y, this]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-! ### Kernel derivatives -/

theorem hasDerivAt_lift (T J : Config hard → Config hard → ℂ) (p q : Config hard) :
    HasDerivAt (fun s : ℝ => lift (fun N => NormedSpace.exp (block T N + s • block J N)) p q)
      (lift (fun N => TraceDerivatives.kernel (block T N) (block T N) (block J N)) p q) 0 := by
  unfold lift
  split_ifs with h
  · let e : Matrix (Sector hard (number q)) (Sector hard (number q)) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun A => A ⟨p, h⟩ ⟨q, rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (LinearMap.toContinuousLinearMap e).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (Kernel.hasDerivAt_line (block T (number q)) (block J (number q)))
  · exact hasDerivAt_const _ _

theorem NP.line {T J : Config hard → Config hard → ℂ} (hT : NP T) (hJ : NP J) (s : ℝ) :
    NP fun p q => T p q + (s : ℂ) * J p q := fun p q h => by
  by_cases h₁ : T p q = 0
  · exact hJ p q fun h₂ => h (by simp [h₁, h₂])
  · exact hT p q h₁

/-- The two-copy kernel derivative obeys the product rule. -/
theorem kernel_double {T J : Config hard → Config hard → ℂ} (hT : NP T) (hJ : NP J) (M : ℕ)
    (p q : Sector₂ hard M) :
    TraceDerivatives.kernel (block₂ (double T) M) (block₂ (double T) M) (block₂ (double J) M) p q =
      lift (fun N => TraceDerivatives.kernel (block T N) (block T N) (block J N)) p.1.1 q.1.1 *
          lift (fun N => NormedSpace.exp (block T N)) p.1.2 q.1.2 +
        lift (fun N => NormedSpace.exp (block T N)) p.1.1 q.1.1 *
          lift (fun N => TraceDerivatives.kernel (block T N) (block T N) (block J N)) p.1.2 q.1.2 := by
  let e : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => A p q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h₁ := (LinearMap.toContinuousLinearMap e).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (Kernel.hasDerivAt_line (block₂ (double T) M) (block₂ (double J) M))
  have h₂ := (hasDerivAt_lift T J p.1.1 q.1.1).mul (hasDerivAt_lift T J p.1.2 q.1.2)
  have hz (r s : Config hard) : lift (fun N => NormedSpace.exp (block T N + (0 : ℝ) • block J N)) r s =
      lift (fun N => NormedSpace.exp (block T N)) r s := by simp only [zero_smul, add_zero]
  rw [hz, hz] at h₂
  refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  have e₁ : block₂ (double T) M + s • block₂ (double J) M =
      block₂ (hard := hard) (double fun p q => T p q + (s : ℂ) * J p q) M := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, block₂, block₂, block₂, double, double, double,
      Complex.real_smul]
    ring
  have e₂ (N : ℕ) : block (hard := hard) (fun p q => T p q + (s : ℂ) * J p q) N =
      block T N + s • block J N := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, block, block, block, Complex.real_smul]
  change NormedSpace.exp (block₂ (double T) M + s • block₂ (double J) M) p q = _
  rw [e₁, exp_double (hT.line hJ s)]
  simp only [e₂]
  rfl

end Bec.Soft

#print axioms Bec.Soft.exp_double
#print axioms Bec.Soft.kernel_double
