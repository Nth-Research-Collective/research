import LeeYang.PNSpace
import LeeYang.Sphere
import LeeYang.GraceThm

/-! Remark 7.1: for `D = 2` and `D = 3` the mean over the sphere is the classical contraction. -/

open MvPolynomial Finset MeasureTheory Challenge

namespace LeeYang

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

variable {m N : ℕ}

/-- The mean of `P` depends only on the function `pfun P`. -/
theorem eval_onSphere_zero {P : PolyS m} (hP : P.IsHomogeneous N) (h : pull P = 0) (s : Sph m) :
    eval (onSphere s) P = 0 := by
  have hv : ∀ x : Option (Fin (m + 2)) → ℂ, x (some 0) ^ 2 + ∑ i : Fin (m + 1), x (some i.succ) ^ 2 = x none ^ 2 →
      x none + x (some 0) ≠ 0 → eval x P = 0 := fun x hx hne => by
    rw [lift_cone x hx hne, eval_smul_homog hP, ← eval_pull, h]; simp
  have hc := onSphere_cone s
  rw [Fin.sum_univ_succ] at hc
  by_cases hne : onSphere s none + onSphere s (some 0) = 0
  · -- the point `(1, -1, 0, …)` is a limit of points of the cone with `X₀ + X₁ ≠ 0`
    have h0 : onSphere s (some 0) = -1 := by
      rw [show onSphere s none = 1 from rfl] at hne; linear_combination hne
    have h1 : ∀ i : Fin (m + 1), onSphere s (some i.succ) = 0 := by
      have h2 : ∑ i : Fin (m + 1), (co s i.succ) ^ 2 = 0 := by
        have h3 : (∑ i : Fin (m + 1), ((co s i.succ : ℝ) : ℂ) ^ 2) = 0 := by
          rw [h0, show onSphere s none = 1 from rfl] at hc
          have h4 : ∀ i : Fin (m + 1), onSphere s (some i.succ) = ((co s i.succ : ℝ) : ℂ) := fun i => rfl
          simp only [h4] at hc; linear_combination hc
        exact_mod_cast h3
      intro i
      have h4 := (sum_eq_zero_iff_of_nonneg fun (i : Fin (m + 1)) _ => sq_nonneg (co s i.succ)).1 h2 i (mem_univ _)
      show ((co s i.succ : ℝ) : ℂ) = 0
      rw [pow_eq_zero_iff two_ne_zero |>.1 h4]; simp
    let c : ℂ → Option (Fin (m + 2)) → ℂ := fun τ o =>
      o.elim (1 + τ ^ 2) (Fin.cons (τ ^ 2 - 1) (Fin.cons (2 * τ) fun _ => 0))
    have hcc : Continuous c := by
      refine continuous_pi fun o => ?_
      cases o with
      | none => show Continuous fun τ : ℂ => 1 + τ ^ 2; fun_prop
      | some k =>
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) k
        · show Continuous fun τ : ℂ => τ ^ 2 - 1; fun_prop
        · show Continuous fun τ : ℂ => 2 * τ; fun_prop
        · exact continuous_const
    have h5 : (fun τ => eval (c τ) P) = fun _ => 0 := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ((MvPolynomial.continuous_eval P).comp hcc)
        continuous_const fun τ hτ => hv _ ?_ ?_
      · rw [Fin.sum_univ_succ]
        simp only [c, Option.elim, Fin.cons_zero, Fin.cons_succ]; simp; ring
      · show 1 + τ ^ 2 + (τ ^ 2 - 1) ≠ 0
        rw [show 1 + τ ^ 2 + (τ ^ 2 - 1) = 2 * τ ^ 2 by ring]
        exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ)
    have h6 : onSphere s = c 0 := by
      funext o
      cases o with
      | none => simp [c, onSphere]
      | some k =>
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [h0]; simp [c]
        · rw [h1]; refine Fin.cases ?_ (fun j => ?_) i <;> simp [c]
    rw [h6]; exact congrFun h5 0
  · exact hv _ hc hne

theorem mean_congr {P Q : PolyS m} (hP : P.IsHomogeneous N) (hQ : Q.IsHomogeneous N) (h : pfun P = pfun Q) :
    mean m P = mean m Q := by
  rw [← sub_eq_zero, ← map_sub, mean_apply]
  simp only [eval_onSphere_zero (hP.sub hQ) (pfun_eq_iff.1 h), integral_zero]

/-- Polynomials that agree on the sphere have the same mean. -/
theorem mean_ext {P Q : PolyS m} (h : ∀ x : Option (Fin (m + 2)) → ℂ, x none = 1 → ∑ k, x (some k) ^ 2 = 1 →
    eval x P = eval x Q) : mean m P = mean m Q := by
  rw [mean_apply, mean_apply]
  congr 1; funext s
  exact h _ rfl (by rw [onSphere_cone]; exact one_pow 2)

/-- `Xᵢ ∂ⱼ - Xⱼ ∂ᵢ` as a derivation. -/
noncomputable def rotD (i j : Fin (m + 2)) : Derivation ℂ (PolyS m) (PolyS m) :=
  (X (some i) : PolyS m) • pderiv (some j) - (X (some j) : PolyS m) • pderiv (some i)

theorem mean_rotD (i j : Fin (m + 2)) (P : PolyS m) : mean m (rotD i j P) = 0 := mean_rot i j P

theorem rotD_X (i j : Fin (m + 2)) (o : Option (Fin (m + 2))) : rotD (m := m) i j (X o) =
    X (some i) * (if o = some j then 1 else 0) - X (some j) * (if o = some i then 1 else 0) := by
  classical
  show (X (some i) : PolyS m) * pderiv (some j) (X o) - X (some j) * pderiv (some i) (X o) = _
  simp only [pderiv_X, Pi.single_apply]

/-- `A = (X₀ + X₁)/2`. -/
noncomputable def Aq (m : ℕ) : PolyS m := C (1 / 2) * (X none + X (some 0))
/-- `B = (X₀ - X₁)/2`. -/
noncomputable def Bq (m : ℕ) : PolyS m := C (1 / 2) * (X none - X (some 0))

theorem hom_lin (a b : ℂ) (o o' : Option (Fin (m + 2))) : (C a * X o + C b * X o' : PolyS m).IsHomogeneous 1 := by
  have h : ∀ (a : ℂ) o, (C a * X o : PolyS m).IsHomogeneous 1 := fun a o => by
    simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X ℂ o)
  exact (h _ _).add (h _ _)

theorem Aq_homog : (Aq m).IsHomogeneous 1 := by
  rw [Aq, mul_add]; exact hom_lin _ _ _ _
theorem Bq_homog : (Bq m).IsHomogeneous 1 := by
  rw [show Bq m = C (1 / 2) * X none + C (-(1 / 2)) * X (some 0) by rw [Bq, C_neg]; ring]; exact hom_lin _ _ _ _

/-- `mean (A^i B^j)`. -/
noncomputable def eAB (m i j : ℕ) : ℂ := mean m (Aq m ^ i * Bq m ^ j)

theorem eAB_add (i j : ℕ) : eAB m (i + 1) j + eAB m i (j + 1) = eAB m i j := by
  rw [eAB, eAB, eAB, ← map_add]
  refine mean_ext fun x h _ => ?_
  simp only [map_add, map_sub, map_mul, map_pow, Aq, Bq, eval_C, eval_X, h]; ring

theorem eAB_zero : eAB m 0 0 = 1 := by simpa [eAB] using mean_X0 (m := m) 0

/-! ### Three components -/

section three

/-- `U = (X₂ + i X₃)/2`. -/
noncomputable def Uq : PolyS 1 := C (1 / 2) * X (some 1) + C (Complex.I / 2) * X (some 2)
/-- `V = (X₂ - i X₃)/2`. -/
noncomputable def Vq : PolyS 1 := C (1 / 2) * X (some 1) + C (-(Complex.I / 2)) * X (some 2)

theorem r12 : rotD (m := 1) 1 2 (Aq 1) = 0 ∧ rotD (m := 1) 1 2 (Bq 1) = 0 ∧
    rotD (m := 1) 1 2 Uq = C Complex.I * Uq ∧ rotD (m := 1) 1 2 Vq = C (-Complex.I) * Vq := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [Aq, Bq, Uq, Vq, ← smul_eq_C_mul, Derivation.map_smul, map_add, map_sub, rotD_X] <;>
  refine MvPolynomial.funext fun x => ?_ <;> simp <;>
  linear_combination (exp := 1) (-(x (some 2)) / 2) * Complex.I_sq

theorem r01 : rotD (m := 1) 0 1 (Aq 1) = C (-(1 / 2)) * (Uq + Vq) ∧ rotD (m := 1) 0 1 (Bq 1) = C (1 / 2) * (Uq + Vq) ∧
    rotD (m := 1) 0 1 Uq = C (1 / 2) * (Aq 1 - Bq 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Aq, Bq, Uq, Vq, ← smul_eq_C_mul, Derivation.map_smul, map_add, map_sub, rotD_X] <;>
  refine MvPolynomial.funext fun x => ?_ <;> simp <;> ring

theorem mean_off {i j k l : ℕ} (h : k ≠ l) : mean 1 (Aq 1 ^ i * Bq 1 ^ j * Uq ^ k * Vq ^ l) = 0 := by
  have h1 := mean_rotD (m := 1) 1 2 (Aq 1 ^ i * Bq 1 ^ j * Uq ^ k * Vq ^ l)
  obtain ⟨hA, hB, hU, hV⟩ := r12
  have hq : ∀ (F : PolyS 1) (n : ℕ) (c : ℂ), n • F ^ (n - 1) * (C c * F) = C (n * c) * F ^ n := by
    intro F n c
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, nsmul_eq_mul, C_mul, pow_succ, map_natCast]; ring
  have h2 : rotD (m := 1) 1 2 (Aq 1 ^ i * Bq 1 ^ j * Uq ^ k * Vq ^ l) =
      (Complex.I * ((k : ℂ) - l)) • (Aq 1 ^ i * Bq 1 ^ j * Uq ^ k * Vq ^ l) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hA, hB, hU, hV, smul_eq_mul, mul_zero, smul_zero, add_zero]
    rw [← smul_mul_assoc, ← smul_mul_assoc, hq, hq, smul_eq_C_mul]
    simp only [C_mul, C_sub, C_neg]; ring
  rw [h2, map_smul, smul_eq_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 ?_))
  exact_mod_cast h

theorem eval_UV {x : Option (Fin 3) → ℂ} (h0 : x none = 1) (h1 : ∑ k, x (some k) ^ 2 = 1) :
    eval x Uq * eval x Vq = eval x (Aq 1) * eval x (Bq 1) := by
  rw [Fin.sum_univ_three] at h1
  simp only [Uq, Vq, Aq, Bq, map_add, map_sub, map_mul, eval_C, eval_X, h0]
  linear_combination h1 / 4 - x (some 2) ^ 2 / 4 * Complex.I_sq

theorem eAB_rec_three (i j : ℕ) : ((j : ℂ) + 1) * eAB 1 (i + 1) j = (i + 1) * eAB 1 i (j + 1) := by
  have h1 := mean_rotD (m := 1) 0 1 (Uq * (Aq 1 ^ i * Bq 1 ^ j))
  obtain ⟨hA, hB, hU⟩ := r01
  have h2 : mean 1 (rotD (m := 1) 0 1 (Uq * (Aq 1 ^ i * Bq 1 ^ j))) =
      mean 1 ((((j : ℂ) + 1) / 2) • (Aq 1 ^ (i + 1) * Bq 1 ^ j) - (((i : ℂ) + 1) / 2) • (Aq 1 ^ i * Bq 1 ^ (j + 1)) +
        ((j : ℂ) / 2) • (Aq 1 ^ i * Bq 1 ^ (j - 1) * Uq ^ 2 * Vq ^ 0) -
        ((i : ℂ) / 2) • (Aq 1 ^ (i - 1) * Bq 1 ^ j * Uq ^ 2 * Vq ^ 0)) := by
    refine mean_ext fun x h0 hs => ?_
    have h3 := eval_UV h0 hs
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hA, hB, hU, smul_eq_mul, nsmul_eq_mul, map_add, map_sub,
      map_mul, map_pow, map_natCast, eval_C, smul_eval]
    generalize eval x (Aq 1) = a at *
    generalize eval x (Bq 1) = b at *
    generalize eval x Uq = u at *
    generalize eval x Vq = v at *
    cases i with
    | zero =>
      cases j with
      | zero => simp; ring
      | succ j => simp; linear_combination ((j : ℂ) + 1) / 2 * b ^ j * h3
    | succ i =>
      cases j with
      | zero => simp; linear_combination (-((i : ℂ) + 1) / 2 * a ^ i) * h3
      | succ j =>
        simp
        linear_combination (((j : ℂ) + 1) / 2 * a ^ (i + 1) * b ^ j - ((i : ℂ) + 1) / 2 * a ^ i * b ^ (j + 1)) * h3
  rw [h2, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, mean_off (by norm_num),
    mean_off (by norm_num)] at h1
  simp only [smul_eq_mul, mul_zero, add_zero, sub_zero] at h1
  show _ * mean 1 _ = _ * mean 1 _
  linear_combination 2 * h1

/-- `mean (A^i B^j) = i! j! / (i + j + 1)!`. -/
theorem eAB_three (i j : ℕ) : eAB 1 i j * ((i + j + 1).factorial : ℂ) = i.factorial * j.factorial := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => simp [eAB_zero]
    | succ i ih =>
      have h1 := eAB_add (m := 1) i 0
      have h2 := eAB_rec_three i 0
      have h3 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
      simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at ih ⊢
      rw [Nat.factorial_succ (i + 1), Nat.factorial_succ i]
      rw [Nat.factorial_succ i] at ih
      push_cast at ih h2 ⊢
      have h4 : eAB 1 (i + 1) 0 * (i + 2) = eAB 1 i 0 * (i + 1) := by linear_combination (i + 1 : ℂ) * h1 + h2
      linear_combination ((i : ℂ) + 1) * (i.factorial : ℂ) * h4 + ((i : ℂ) + 1) * ih
  | succ j ih =>
    have h1 := ih (i + 1)
    have h2 := eAB_rec_three i j
    have h3 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
    rw [show i + 1 + j + 1 = i + (j + 1) + 1 by ring, Nat.factorial_succ i] at h1
    rw [Nat.factorial_succ j]
    push_cast at h1 ⊢
    refine mul_left_cancel₀ h3 ?_
    linear_combination (-((i + (j + 1) + 1).factorial : ℂ)) * h2 + ((j : ℂ) + 1) * h1

/-- The polynomial `M_{ab}` of degree `N` with `pfun M_{ab} = uᵃ vᵇ`. -/
noncomputable def Mon (N a b : ℕ) : PolyS 1 :=
  Aq 1 ^ (N - max a b) * Bq 1 ^ min a b * Uq ^ (a - b) * Vq ^ (b - a)

theorem Mon_homog {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) : (Mon N a b).IsHomogeneous N := by
  have h := (((Aq_homog (m := 1)).pow (N - max a b)).mul ((Bq_homog (m := 1)).pow (min a b))).mul
    (((hom_lin (m := 1) _ _ _ _ : Uq.IsHomogeneous 1)).pow (a - b)) |>.mul
    (((hom_lin (m := 1) _ _ _ _ : Vq.IsHomogeneous 1)).pow (b - a))
  rw [show 1 * (N - max a b) + 1 * min a b + 1 * (a - b) + 1 * (b - a) = N by omega] at h
  exact h

theorem pfun_Mon (N a b : ℕ) : pfun (m := 1) (Mon N a b) =
    fun q => (q 0 + Complex.I * q 1) ^ a * (q 0 - Complex.I * q 1) ^ b := by
  funext q
  have e : ∀ o, Challenge.Xq (m := 1) q o = Xq q o := fun _ => rfl
  have h0 : Xq (m := 1) q none = 1 + (q 0 ^ 2 + q 1 ^ 2) := by rw [Xq_none, Fin.sum_univ_two]
  have h1 : Xq (m := 1) q (some 0) = 1 - (q 0 ^ 2 + q 1 ^ 2) := by rw [Xq_zero, Fin.sum_univ_two]
  have h2 : Xq (m := 1) q (some 1) = 2 * q 0 := rfl
  have h3 : Xq (m := 1) q (some 2) = 2 * q 1 := rfl
  show eval _ _ = _
  simp only [Mon, Aq, Bq, Uq, Vq, map_mul, map_pow, map_add, map_sub, eval_C, eval_X, e, h0, h1, h2, h3]
  rw [show (1 / 2 : ℂ) * (1 + (q 0 ^ 2 + q 1 ^ 2) + (1 - (q 0 ^ 2 + q 1 ^ 2))) = 1 by ring,
    show (1 / 2 : ℂ) * (1 + (q 0 ^ 2 + q 1 ^ 2) - (1 - (q 0 ^ 2 + q 1 ^ 2))) =
      (q 0 + Complex.I * q 1) * (q 0 - Complex.I * q 1) by linear_combination q 1 ^ 2 * Complex.I_sq,
    show (1 / 2 : ℂ) * (2 * q 0) + Complex.I / 2 * (2 * q 1) = q 0 + Complex.I * q 1 by ring,
    show (1 / 2 : ℂ) * (2 * q 0) + -(Complex.I / 2) * (2 * q 1) = q 0 - Complex.I * q 1 by ring,
    one_pow, one_mul, mul_pow]
  have ha : ∀ x : ℂ, x ^ a = x ^ min a b * x ^ (a - b) := fun x => by rw [← pow_add]; congr 1; omega
  have hb : ∀ x : ℂ, x ^ b = x ^ min a b * x ^ (b - a) := fun x => by rw [← pow_add]; congr 1; omega
  rw [ha, hb]; ring

theorem mean_Mon {N a b : ℕ} (ha : a ≤ N) :
    mean 1 (Mon N a b) = if a = b then 1 / (N + 1) * ((N.choose a : ℂ))⁻¹ else 0 := by
  split_ifs with h
  · subst h
    have h1 := eAB_three (N - a) a
    have h2 : (N.choose a : ℂ) * a.factorial * (N - a).factorial = N.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
    rw [show N - a + a + 1 = N + 1 by omega, Nat.factorial_succ] at h1
    have h3 : (N.choose a : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
    have h4 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
    have h5 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    have h6 : mean 1 (Mon N a a) = eAB 1 (N - a) a := by simp [Mon, eAB]
    rw [h6]
    push_cast at h1
    field_simp
    refine mul_right_cancel₀ h5 ?_
    linear_combination (N.choose a : ℂ) * h1 + h2
  · exact mean_off (by omega)

/-- `P` in the variables `A, B, U, V`. -/
theorem eval_three (P : PolyS 1) (q : Fin 2 → ℂ) : eval (Xq (m := 1) q) P =
    eval (![1, (q 0 + Complex.I * q 1) * (q 0 - Complex.I * q 1), q 0 + Complex.I * q 1, q 0 - Complex.I * q 1] : Fin 4 → ℂ)
      (aeval (fun o : Option (Fin 3) => (o.elim (X 0 + X 1) ![X 0 - X 1, X 2 + X 3, C (-Complex.I) * (X 2 - X 3)] :
        MvPolynomial (Fin 4) ℂ)) P) := by
  rw [eval_aeval_mv]
  congr 2; funext o
  cases o with
  | none =>
    rw [Xq_none, Fin.sum_univ_two]; simp; linear_combination q 1 ^ 2 * Complex.I_sq
  | some k =>
    fin_cases k
    · show 1 - ∑ i, q i ^ 2 = _
      rw [Fin.sum_univ_two]; simp; linear_combination q 1 ^ 2 * Complex.I_sq
    · show 2 * q 0 = _
      simp; ring
    · show 2 * q 1 = _
      simp; linear_combination 2 * q 1 * Complex.I_sq

/-- `∑_{a, b ≤ N} c_{ab} M_{ab}`. -/
noncomputable def SMon (N : ℕ) (c : ℕ → ℕ → ℂ) : PolyS 1 :=
  ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), c k l • Mon N k l

theorem SMon_homog (N : ℕ) (c : ℕ → ℕ → ℂ) : (SMon N c).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun k hk => IsHomogeneous.sum _ _ _ fun l hl => ?_
  exact (homogeneousSubmodule _ ℂ N).smul_mem _
    (Mon_homog (Nat.lt_succ_iff.1 (mem_range.1 hk)) (Nat.lt_succ_iff.1 (mem_range.1 hl)))

theorem pfun_SMon (N : ℕ) (c : ℕ → ℕ → ℂ) : pfun (m := 1) (SMon N c) = fun q =>
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), c k l * (q 0 + Complex.I * q 1) ^ k * (q 0 - Complex.I * q 1) ^ l := by
  funext q
  show eval _ _ = _
  simp only [SMon, map_sum, smul_eval]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [show eval _ (Mon N k l) = _ from congrFun (pfun_Mon N k l) q]; ring

theorem mean_SMon (N : ℕ) (c : ℕ → ℕ → ℂ) :
    mean 1 (SMon N c) = 1 / (N + 1) * ∑ k ∈ range (N + 1), ((N.choose k : ℂ))⁻¹ * c k k := by
  simp only [SMon, map_sum, map_smul, smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [sum_eq_single k (fun l _ hl => by rw [mean_Mon hk', if_neg hl.symm, mul_zero]) (fun h => absurd hk h),
    mean_Mon hk', if_pos rfl]
  ring

theorem rem_7_1_three : Rem_7_1_three := by
  unfold Rem_7_1_three
  intro u v S
  have hL : ∀ q : Fin 2 → ℂ, Challenge.lieNorm (m := 1) q = max ‖u q‖ ‖v q‖ := by
    intro q
    have h1 : ∑ i, ‖q i‖ ^ 2 = (‖u q‖ ^ 2 + ‖v q‖ ^ 2) / 2 := by
      rw [Fin.sum_univ_two]
      simp only [u, v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; ring
    have h2 : ‖∑ i, q i ^ 2‖ = ‖u q‖ * ‖v q‖ := by
      rw [Fin.sum_univ_two, ← norm_mul]; congr 1
      simp only [u, v]; linear_combination q 1 ^ 2 * Complex.I_sq
    have h3 : (∑ i, ‖q i‖ ^ 2) ^ 2 - ‖∑ i, q i ^ 2‖ ^ 2 = ((‖u q‖ ^ 2 - ‖v q‖ ^ 2) / 2) ^ 2 := by
      rw [h1, h2]; ring
    rw [show Challenge.lieNorm (m := 1) q = Real.sqrt (∑ i, ‖q i‖ ^ 2 + Real.sqrt ((∑ i, ‖q i‖ ^ 2) ^ 2 -
      ‖∑ i, q i ^ 2‖ ^ 2)) from rfl, h3, Real.sqrt_sq_eq_abs, h1]
    have hu := norm_nonneg (u q)
    have hv := norm_nonneg (v q)
    rcases le_total ‖u q‖ ‖v q‖ with h | h
    · rw [max_eq_right h, abs_of_nonpos (by nlinarith)]
      rw [show (‖u q‖ ^ 2 + ‖v q‖ ^ 2) / 2 + -((‖u q‖ ^ 2 - ‖v q‖ ^ 2) / 2) = ‖v q‖ ^ 2 by ring, Real.sqrt_sq hv]
    · rw [max_eq_left h, abs_of_nonneg (by nlinarith)]
      rw [show (‖u q‖ ^ 2 + ‖v q‖ ^ 2) / 2 + (‖u q‖ ^ 2 - ‖v q‖ ^ 2) / 2 = ‖u q‖ ^ 2 by ring, Real.sqrt_sq hu]
  refine ⟨hL, fun x => by simp [u, v, sub_eq_add_neg], fun N => ?_⟩
  have hmean : ∀ P : PolyS 1, P.IsHomogeneous N → ∀ c, (pfun (m := 1) P = fun q => S N c (u q) (v q)) →
      ∫ s : Challenge.Sph 1, eval (Challenge.onSphere s) P ∂(Challenge.sigma 1) =
        1 / (N + 1) * ∑ k ∈ range (N + 1), ((N.choose k : ℂ))⁻¹ * c k k := fun P hP c h => by
    rw [← mean_SMon]; exact mean_congr hP (SMon_homog N c) (h.trans (pfun_SMon N c).symm)
  refine ⟨fun p => ⟨fun hp => ?_, ?_⟩, hmean, fun c h h0 => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_PN.1 hp
    classical
    set f : Option (Fin 3) → MvPolynomial (Fin 4) ℂ := fun o =>
      o.elim (X 0 + X 1) ![X 0 - X 1, X 2 + X 3, C (-Complex.I) * (X 2 - X 3)]
    have hX : ∀ i : Fin 4, (X i : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ
    have hf : ∀ o, (f o).IsHomogeneous 1 := by
      intro o
      cases o with
      | none => exact (hX 0).add (hX 1)
      | some k =>
        fin_cases k
        · exact (hX 0).sub (hX 1)
        · exact (hX 2).add (hX 3)
        · exact (isHomogeneous_C (Fin 4) (-Complex.I)).mul ((hX 2).sub (hX 3))
    have hQ : (aeval f P).IsHomogeneous N := by simpa using hP.aeval f hf
    set Q := aeval f P with hQd
    refine ⟨fun a b => ∑ d ∈ Q.support, if d 1 + d 2 = a ∧ d 1 + d 3 = b then coeff d Q else 0, funext fun q => ?_⟩
    show eval _ P = _
    rw [show eval (Challenge.Xq (m := 1) q) P = _ from eval_three P q, eval_eq']
    show _ = ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), _ * _ * _
    simp only [sum_mul]
    simp_rw [sum_comm (t := Q.support)]
    refine sum_congr rfl fun d hd => ?_
    have h1 : d 0 + d 1 + d 2 + d 3 = N := by
      have := hQ (mem_support_iff.1 hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four] at this
      simpa using this
    rw [sum_eq_single (d 1 + d 2), sum_eq_single (d 1 + d 3), if_pos ⟨rfl, rfl⟩, Fin.prod_univ_four]
    · show coeff d Q * (1 ^ d 0 * (u q * v q) ^ d 1 * u q ^ d 2 * v q ^ d 3) =
        coeff d Q * u q ^ (d 1 + d 2) * v q ^ (d 1 + d 3)
      generalize u q = a
      generalize v q = b
      rw [one_pow]; ring
    · intro l _ hl; rw [if_neg fun h => hl h.2.symm]; simp
    · intro h; exact absurd (mem_range.2 (by omega)) h
    · intro k _ hk; exact sum_eq_zero fun l _ => by rw [if_neg fun h => hk h.1.symm]; simp
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · rintro ⟨c, rfl⟩
    exact mem_PN.2 ⟨SMon N c, SMon_homog N c, pfun_SMon N c⟩
  · have h1 := grace (SMon_homog N c) fun q hq => by
      have h2 := hL q
      have h3 : max ‖u q‖ ‖v q‖ ≤ 1 := by rw [← h2]; exact hq
      rw [show eval (Xq (m := 1) q) (SMon N c) = _ from congrFun (pfun_SMon N c) q]
      exact h _ _ ((le_max_left _ _).trans h3) ((le_max_right _ _).trans h3)
    exact h1 (((mean_SMon N c).trans (by rw [h0, mul_zero])))

end three

/-! ### Two components -/

section two

/-- `W = X₂/2`. -/
noncomputable def Wq : PolyS 0 := C (1 / 2) * X (some 1)

theorem w01 : rotD (m := 0) 0 1 (Aq 0) = -Wq ∧ rotD (m := 0) 0 1 (Bq 0) = Wq ∧
    rotD (m := 0) 0 1 Wq = C (1 / 2) * (Aq 0 - Bq 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Aq, Bq, Wq, ← smul_eq_C_mul, Derivation.map_smul, map_add, map_sub, rotD_X] <;>
  refine MvPolynomial.funext fun x => ?_ <;> simp
  ring

/-- `mean (A^i B^j W)`. -/
noncomputable def oAB (i j : ℕ) : ℂ := mean 0 (Aq 0 ^ i * Bq 0 ^ j * Wq)

theorem oAB_add (i j : ℕ) : oAB (i + 1) j + oAB i (j + 1) = oAB i j := by
  rw [oAB, oAB, oAB, ← map_add]
  refine mean_ext fun x h _ => ?_
  simp only [map_add, map_sub, map_mul, map_pow, Aq, Bq, eval_C, eval_X, h]; ring

theorem oAB_rec (i j : ℕ) : ((j : ℂ) + 1) * oAB (i + 1) j = (i + 1) * oAB i (j + 1) := by
  have h1 := mean_rotD (m := 0) 0 1 (Aq 0 ^ (i + 1) * Bq 0 ^ (j + 1))
  obtain ⟨hA, hB, -⟩ := w01
  have h2 : rotD (m := 0) 0 1 (Aq 0 ^ (i + 1) * Bq 0 ^ (j + 1)) =
      ((j : ℂ) + 1) • (Aq 0 ^ (i + 1) * Bq 0 ^ j * Wq) - ((i : ℂ) + 1) • (Aq 0 ^ i * Bq 0 ^ (j + 1) * Wq) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hA, hB, smul_eq_mul, nsmul_eq_mul, smul_eq_C_mul,
      Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast; ring
  rw [h2, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  exact sub_eq_zero.1 h1

theorem oAB_eq_zero (i j : ℕ) : oAB i j = 0 := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero =>
      have h := mean_rotD (m := 0) 0 1 (Bq 0)
      rw [w01.2.1] at h
      simpa [oAB] using h
    | succ i ih =>
      have h1 := oAB_add i 0
      have h2 := oAB_rec i 0
      have h3 : (i : ℂ) + 2 ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
      refine (mul_eq_zero.1 (?_ : ((i : ℂ) + 2) * oAB (i + 1) 0 = 0)).resolve_left h3
      push_cast at h2
      linear_combination ((i : ℂ) + 1) * h1 + h2 + ((i : ℂ) + 1) * ih
  | succ j ih =>
    have h2 := oAB_rec i j
    have h3 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
    rw [ih, mul_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left h3

theorem eAB_rec_two (i j : ℕ) : (2 * (j : ℂ) + 1) * eAB 0 (i + 1) j = (2 * i + 1) * eAB 0 i (j + 1) := by
  have h1 := mean_rotD (m := 0) 0 1 (Wq * (Aq 0 ^ i * Bq 0 ^ j))
  obtain ⟨hA, hB, hW⟩ := w01
  have h2 : mean 0 (rotD (m := 0) 0 1 (Wq * (Aq 0 ^ i * Bq 0 ^ j))) =
      mean 0 (((j : ℂ) + 1 / 2) • (Aq 0 ^ (i + 1) * Bq 0 ^ j) - ((i : ℂ) + 1 / 2) • (Aq 0 ^ i * Bq 0 ^ (j + 1))) := by
    refine mean_ext fun x h0 hs => ?_
    have h3 : eval x Wq * eval x Wq = eval x (Aq 0) * eval x (Bq 0) := by
      rw [Fin.sum_univ_two] at hs
      simp only [Wq, Aq, Bq, map_add, map_sub, map_mul, eval_C, eval_X, h0]
      linear_combination hs / 4
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hA, hB, hW, smul_eq_mul, nsmul_eq_mul, map_add, map_sub,
      map_mul, map_pow, map_natCast, eval_C, smul_eval, map_neg]
    generalize eval x (Aq 0) = a at *
    generalize eval x (Bq 0) = b at *
    generalize eval x Wq = w at *
    cases i with
    | zero =>
      cases j with
      | zero => simp; ring
      | succ j => simp; linear_combination ((j : ℂ) + 1) * b ^ j * h3
    | succ i =>
      cases j with
      | zero => simp; linear_combination (-((i : ℂ) + 1) * a ^ i) * h3
      | succ j =>
        simp
        linear_combination (((j : ℂ) + 1) * a ^ (i + 1) * b ^ j - ((i : ℂ) + 1) * a ^ i * b ^ (j + 1)) * h3
  rw [h2, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  show _ * mean 0 _ = _ * mean 0 _
  linear_combination 2 * h1

/-- `mean (A^i B^j) = (2i)! (2j)! / (4^{i+j} i! j! (i+j)!)`. -/
theorem eAB_two (i j : ℕ) : eAB 0 i j * (4 ^ (i + j) * i.factorial * j.factorial * (i + j).factorial) =
    (2 * i).factorial * (2 * j).factorial := by
  have hf : ∀ n : ℕ, ((2 * (n + 1)).factorial : ℂ) = 2 * (n + 1) * (2 * n + 1) * (2 * n).factorial := fun n => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => simp [eAB_zero]
    | succ i ih =>
      have h1 := eAB_add (m := 0) i 0
      have h2 := eAB_rec_two i 0
      rw [hf, Nat.add_zero, Nat.factorial_succ i, pow_succ]
      simp only [add_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at ih ⊢
      push_cast at h2 ⊢
      have h4 : eAB 0 (i + 1) 0 * (2 * i + 2) = eAB 0 i 0 * (2 * i + 1) := by
        linear_combination (2 * i + 1 : ℂ) * h1 + h2
      linear_combination (2 * ((i : ℂ) + 1) * (4 ^ i * i.factorial * i.factorial)) * h4 +
        2 * ((i : ℂ) + 1) * (2 * i + 1) * ih
  | succ j ih =>
    have h1 := ih (i + 1)
    have h2 := eAB_rec_two i j
    have h3 : 2 * (i : ℂ) + 1 ≠ 0 := by exact_mod_cast (2 * i).succ_ne_zero
    have h5 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
    rw [hf, show i + 1 + j = i + (j + 1) by ring, Nat.factorial_succ i] at h1
    rw [hf, Nat.factorial_succ j]
    push_cast at h1 ⊢
    refine mul_left_cancel₀ (mul_ne_zero h3 h5) ?_
    linear_combination (-(((i : ℂ) + 1) * (j + 1) * (4 ^ (i + (j + 1)) * i.factorial * j.factorial *
      (i + (j + 1)).factorial))) * h2 + ((2 * (j : ℂ) + 1) * (j + 1)) * h1

/-- The polynomial of degree `N` that gives `q^j`. -/
noncomputable def Mtwo (N j : ℕ) : PolyS 0 := Aq 0 ^ (N - (j + 1) / 2) * Bq 0 ^ (j / 2) * Wq ^ (j % 2)

theorem Mtwo_homog {N j : ℕ} (hj : j ≤ 2 * N) : (Mtwo N j).IsHomogeneous N := by
  have hW : Wq.IsHomogeneous 1 := by
    exact (isHomogeneous_C (Option (Fin 2)) (1 / 2 : ℂ)).mul (isHomogeneous_X ℂ (some 1))
  have h := (((Aq_homog (m := 0)).pow (N - (j + 1) / 2)).mul ((Bq_homog (m := 0)).pow (j / 2))).mul (hW.pow (j % 2))
  rw [show 1 * (N - (j + 1) / 2) + 1 * (j / 2) + 1 * (j % 2) = N by omega] at h
  exact h

theorem pfun_Mtwo (N j : ℕ) : pfun (m := 0) (Mtwo N j) = fun q => q 0 ^ j := by
  funext q
  have e : ∀ o, Challenge.Xq (m := 0) q o = Xq q o := fun _ => rfl
  have h0 : Xq (m := 0) q none = 1 + q 0 ^ 2 := by rw [Xq_none, Fin.sum_univ_one]
  have h1 : Xq (m := 0) q (some 0) = 1 - q 0 ^ 2 := by rw [Xq_zero, Fin.sum_univ_one]
  have h2 : Xq (m := 0) q (some 1) = 2 * q 0 := rfl
  show eval _ _ = _
  simp only [Mtwo, Aq, Bq, Wq, map_mul, map_pow, map_add, map_sub, eval_C, eval_X, e, h0, h1, h2]
  rw [show (1 / 2 : ℂ) * (1 + q 0 ^ 2 + (1 - q 0 ^ 2)) = 1 by ring,
    show (1 / 2 : ℂ) * (1 + q 0 ^ 2 - (1 - q 0 ^ 2)) = q 0 ^ 2 by ring,
    show (1 / 2 : ℂ) * (2 * q 0) = q 0 by ring, one_pow, one_mul, ← pow_mul, ← pow_add]
  congr 1; omega

theorem coeff_sq (N n : ℕ) : ((1 + Polynomial.X ^ 2 : Polynomial ℂ) ^ N).coeff n =
    if 2 ∣ n then (N.choose (n / 2) : ℂ) else 0 := by
  have h : (1 + Polynomial.X ^ 2 : Polynomial ℂ) ^ N = Polynomial.expand ℂ 2 ((1 + Polynomial.X) ^ N) := by simp
  rw [h, Polynomial.coeff_expand two_pos]
  simp only [Polynomial.coeff_one_add_X_pow]

theorem mean_Mtwo {N j : ℕ} (hj : j ≤ 2 * N) : mean 0 (Mtwo N j) = (2 * N).choose N / 4 ^ N *
    ((-1) ^ j * ((1 + Polynomial.X ^ 2 : Polynomial ℂ) ^ N).coeff (2 * N - j) / ((2 * N).choose j)) := by
  rw [coeff_sq]
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hk : k ≤ N := by omega
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [if_pos (by omega), show (2 * (k + l) - 2 * k) / 2 = l by omega]
    have h0 : mean 0 (Mtwo (k + l) (2 * k)) = eAB 0 l k := by
      rw [Mtwo, show k + l - (2 * k + 1) / 2 = l by omega, show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega,
        pow_zero, mul_one]; rfl
    have h1 := eAB_two l k
    have hc : ∀ a b : ℕ, ((a + b).choose a : ℂ) = (a + b).factorial / (a.factorial * b.factorial) := fun a b => by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at this
      have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
      have hb : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
      rw [eq_div_iff (mul_ne_zero ha hb), ← mul_assoc]; exact_mod_cast this
    have hn : ∀ a : ℕ, (a.factorial : ℂ) ≠ 0 := fun a => by exact_mod_cast a.factorial_ne_zero
    have c1 : ((2 * (k + l)).choose (k + l) : ℂ) =
        (2 * (k + l)).factorial / ((k + l).factorial * (k + l).factorial) := by
      have := hc (k + l) (k + l); rwa [← two_mul] at this
    have c2 : ((2 * (k + l)).choose (2 * k) : ℂ) = (2 * (k + l)).factorial / ((2 * k).factorial * (2 * l).factorial) := by
      have := hc (2 * k) (2 * l); rwa [← mul_add] at this
    have c3 : ((k + l).choose l : ℂ) = (k + l).factorial / (l.factorial * k.factorial) := by
      have := hc l k; rwa [add_comm l k] at this
    rw [h0, c1, c2, c3, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [add_comm l k] at h1
    have a1 := hn k
    have a2 := hn l
    have a3 := hn (k + l)
    have a4 := hn (2 * k)
    have a5 := hn (2 * l)
    have a6 := hn (2 * (k + l))
    field_simp
    linear_combination h1
  · rw [if_neg (by omega), mul_zero, zero_div, mul_zero, Mtwo, show (2 * k + 1) % 2 = 1 by omega, pow_one]
    exact oAB_eq_zero _ _

/-- `∑_{j ≤ 2N} c_j M_j`. -/
noncomputable def STwo (N : ℕ) (c : ℕ → ℂ) : PolyS 0 := ∑ j ∈ range (2 * N + 1), c j • Mtwo N j

theorem STwo_homog (N : ℕ) (c : ℕ → ℂ) : (STwo N c).IsHomogeneous N :=
  IsHomogeneous.sum _ _ _ fun _ hk => (homogeneousSubmodule _ ℂ N).smul_mem _
    (Mtwo_homog (Nat.lt_succ_iff.1 (mem_range.1 hk)))

theorem pfun_STwo (N : ℕ) (c : ℕ → ℂ) :
    pfun (m := 0) (STwo N c) = fun q => ∑ j ∈ range (2 * N + 1), c j * q 0 ^ j := by
  funext q
  show eval _ _ = _
  simp only [STwo, map_sum, smul_eval]
  exact sum_congr rfl fun k _ => by rw [show eval _ (Mtwo N k) = _ from congrFun (pfun_Mtwo N k) q]

theorem rem_7_1_two : Rem_7_1_two := by
  refine ⟨fun q => ?_, fun N => ⟨fun p => ⟨fun hp => ?_, ?_⟩, fun P hP c h => ?_⟩⟩
  · show Real.sqrt (∑ i, ‖q i‖ ^ 2 + Real.sqrt ((∑ i, ‖q i‖ ^ 2) ^ 2 - ‖∑ i, q i ^ 2‖ ^ 2)) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one, norm_pow, sub_self, Real.sqrt_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  · obtain ⟨P, hP, rfl⟩ := mem_PN.1 hp
    let f : Option (Fin 2) → Polynomial ℂ := fun o =>
      o.elim (1 + Polynomial.X ^ 2) ![1 - Polynomial.X ^ 2, 2 * Polynomial.X]
    have hf : ∀ o, (f o).natDegree ≤ 2 := by
      intro o
      cases o with
      | none => show (1 + Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2; compute_degree
      | some k =>
        fin_cases k
        · show (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2; compute_degree
        · show (2 * Polynomial.X : Polynomial ℂ).natDegree ≤ 2; compute_degree; norm_num
    have hd := MvPolynomial.aeval_natDegree_le P hP.totalDegree_le f hf
    refine ⟨(aeval f P).coeff, funext fun q => ?_⟩
    have h1 := Polynomial.eval_eq_sum_range' (p := aeval f P) (n := 2 * N + 1) (by omega) (q 0)
    refine Eq.trans ?_ h1
    show eval (Xq (m := 0) q) P = Polynomial.evalRingHom (q 0) (aeval f P)
    rw [aeval_def, hom_eval₂, eval, coe_eval₂Hom]
    congr 1
    · ext; simp
    · funext o
      cases o with
      | none => rw [Xq_none, Fin.sum_univ_one]; simp [f]
      | some k =>
        fin_cases k
        · show 1 - ∑ i, q i ^ 2 = _
          rw [Fin.sum_univ_one]; simp [f]
        · show 2 * q 0 = _
          simp [f]
  · rintro ⟨c, rfl⟩
    exact mem_PN.2 ⟨STwo N c, STwo_homog N c, pfun_STwo N c⟩
  · refine (mean_congr hP (STwo_homog N c) (h.trans (pfun_STwo N c).symm)).trans ?_
    simp only [STwo, map_sum, map_smul, smul_eq_mul]
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mean_Mtwo (Nat.lt_succ_iff.1 (mem_range.1 hk))]; ring

end two

end LeeYang
