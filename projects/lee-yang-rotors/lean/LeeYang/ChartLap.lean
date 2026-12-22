import LeeYang.Chart

/-! In the Cayley chart the Laplacian of the sphere becomes the flat wave operator at the
boundary points that matter. -/

open MvPolynomial Finset

set_option linter.unusedSectionVars false

namespace LeeYang

section general
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem first_chain (P : MvPolynomial σ ℂ) (φ : σ → MvPolynomial τ ℂ) (v : τ → ℂ) (a : τ) :
    eval v (pderiv a (aeval φ P)) =
      D1 P (fun i => eval v (φ i)) (fun i => eval v (pderiv a (φ i))) := by
  rw [pderiv_aeval_mv, map_sum, D1]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_aeval_mv, mul_comm]

theorem second_chain (P : MvPolynomial σ ℂ) (φ : σ → MvPolynomial τ ℂ) (v : τ → ℂ) (a : τ) :
    eval v (pderiv a (pderiv a (aeval φ P))) =
      D2 P (fun i => eval v (φ i)) (fun i => eval v (pderiv a (φ i)))
        (fun i => eval v (pderiv a (φ i))) +
      D1 P (fun i => eval v (φ i)) (fun i => eval v (pderiv a (pderiv a (φ i)))) := by
  rw [pderiv_aeval_mv, map_sum, map_sum, D1, D2_symm, D2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_aeval_mv,
    first_chain, D1, add_comm, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [pderiv_comm]; ring
  · ring

theorem euler_one {P : MvPolynomial σ ℂ} {N : ℕ} (hP : P.IsHomogeneous N) (x : σ → ℂ) :
    D1 P x x = N * eval x P := by
  have := congrArg (eval x) hP.sum_X_mul_pderiv
  rw [map_sum] at this
  simpa [D1] using this

theorem euler_two {P : MvPolynomial σ ℂ} {N : ℕ} (hP : P.IsHomogeneous N) (x u : σ → ℂ) :
    D2 P x x u = ((N - 1 : ℕ) : ℂ) * D1 P x u := by
  rw [D2, sum_comm, D1, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := euler_one (hP.pderiv (i := j)) x
  rw [D1] at h
  calc ∑ i, x i * u j * eval x (pderiv i (pderiv j P))
      = u j * ∑ i, x i * eval x (pderiv i (pderiv j P)) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h]; ring

end general

variable {m : ℕ}

/-- The spatial part of a vector. -/
def spat (x : Option (Fin (m + 2)) → ℂ) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 0 fun j => x (some j)

theorem D1_spat (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (x u : Option (Fin (m + 2)) → ℂ) :
    D1 P x (spat u) = ∑ j, u (some j) * eval x (pderiv (some j) P) := by
  rw [D1, Fintype.sum_option]; simp [spat]

theorem eval_euler (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (x : Option (Fin (m + 2)) → ℂ) :
    eval x (euler P) = D1 P x (spat x) := by
  rw [D1_spat, euler, map_sum]; simp

theorem eval_euler_euler (P : MvPolynomial (Option (Fin (m + 2))) ℂ)
    (x : Option (Fin (m + 2)) → ℂ) :
    eval x (euler (euler P)) = D2 P x (spat x) (spat x) + D1 P x (spat x) := by
  classical
  rw [eval_euler, D1_spat]
  have h : ∀ k, eval x (pderiv (some k) (euler P)) =
      eval x (pderiv (some k) P) +
        ∑ j, x (some j) * eval x (pderiv (some k) (pderiv (some j) P)) := by
    intro k
    rw [euler, map_sum, map_sum]
    have : ∀ j, eval x (pderiv (some k) (X (some j) * pderiv (some j) P)) =
        (if j = k then eval x (pderiv (some k) P) else 0) +
          x (some j) * eval x (pderiv (some k) (pderiv (some j) P)) := by
      intro j
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X]
      by_cases hj : j = k
      · subst hj; simp [add_comm]
      · have : (some j : Option (Fin (m + 2))) ≠ some k := fun h => hj (Option.some.inj h)
        rw [Pi.single_apply, if_neg this, if_neg hj]; simp
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib]; simp
  rw [sum_congr rfl fun k _ => by rw [h k, mul_add], sum_add_distrib, D1_spat, add_comm]
  congr 1
  rw [D2, Fintype.sum_option]
  simp only [spat, Option.elim, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_option, mul_sum]
  simp [mul_assoc]

theorem eval_lap (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (x : Option (Fin (m + 2)) → ℂ) :
    eval x (lap P) = x none ^ 2 * ∑ j, eval x (pderiv (some j) (pderiv (some j) P))
      - D2 P x (spat x) (spat x) - (m + 1) * D1 P x (spat x) := by
  rw [lap, map_sub, map_sub, map_mul, map_pow, eval_X, map_sum, eval_euler_euler, smul_eval,
    eval_euler]
  ring

variable (F : Frame m)

/-- `e₀ - ρ`. -/
noncomputable def Frame.w : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 1 (Fin.cons (Complex.I * F.a) fun i => -(F.r * F.β 0 i))
/-- `ρ`. -/
noncomputable def Frame.rho : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 0 (Fin.cons (-(Complex.I * F.a)) fun i => F.r * F.β 0 i)
/-- The time direction of the tangent space. -/
noncomputable def Frame.fE : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 0 (Fin.cons (-(Complex.I * F.r)) fun i => F.a * F.β 0 i)
/-- The space directions of the tangent space. -/
noncomputable def Frame.f (j : Fin m) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 0 (Fin.cons 0 fun i => F.β j.succ i)
/-- `e₀`. -/
noncomputable def eO : Option (Fin (m + 2)) → ℂ := Pi.single none 1

theorem Frame.w_eq : F.w = eO + (-1 : ℂ) • F.rho := by
  funext o
  cases o with
  | none => simp [Frame.w, Frame.rho, eO]
  | some j => refine Fin.cases ?_ (fun i => ?_) j <;> simp [Frame.w, Frame.rho, eO]

theorem Frame.complete (p q : Option (Fin (m + 2))) :
    ∑ j, F.f j p * F.f j q - F.fE p * F.fE q + F.rho p * F.rho q =
      if p = q ∧ p ≠ none then 1 else 0 := by
  have hr : (F.r : ℂ) ^ 2 = 1 + (F.a : ℂ) ^ 2 := by
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) F.hr
  have hcol : ∀ i j, (F.β 0 i : ℂ) * F.β 0 j + ∑ k : Fin m, (F.β k.succ i : ℂ) * F.β k.succ j =
      if i = j then 1 else 0 := by
    intro i j
    have := congrArg (fun t : ℝ => (t : ℂ)) (F.col i j)
    rw [Fin.sum_univ_succ] at this
    push_cast at this
    rw [this]; split_ifs <;> simp
  cases p with
  | none => simp [Frame.f, Frame.fE, Frame.rho]
  | some p =>
    cases q with
    | none => simp [Frame.f, Frame.fE, Frame.rho]
    | some q =>
      refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun k => ?_) q
      · simp only [Frame.f, Frame.fE, Frame.rho, Option.elim, Fin.cons_zero, mul_zero,
          sum_const_zero]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true]
        linear_combination (-(F.r : ℂ) ^ 2 + (F.a : ℂ) ^ 2) * Complex.I_sq + hr
      · simp only [Frame.f, Frame.fE, Frame.rho, Option.elim, Fin.cons_zero, Fin.cons_succ,
          zero_mul, sum_const_zero]
        rw [if_neg (fun h => by have := congrArg Fin.val (Option.some.inj h.1); simp at this)]
        ring
      · simp only [Frame.f, Frame.fE, Frame.rho, Option.elim, Fin.cons_zero, Fin.cons_succ,
          mul_zero, sum_const_zero]
        rw [if_neg (fun h => by have := congrArg Fin.val (Option.some.inj h.1); simp at this)]
        ring
      · simp only [Frame.f, Frame.fE, Frame.rho, Option.elim, Fin.cons_succ]
        have h := hcol i k
        have e : (if (some i.succ : Option (Fin (m + 2))) = some k.succ ∧
            (some i.succ : Option (Fin (m + 2))) ≠ none then (1 : ℂ) else 0) =
            if i = k then 1 else 0 := by simp
        rw [e, ← h]
        linear_combination (F.β 0 i : ℂ) * F.β 0 k * hr

/-- The coordinates of the chart as polynomials. -/
noncomputable def kapP (m : ℕ) : MvPolynomial (Option (Fin m)) ℂ :=
  C (1 / 4) * (-X none ^ 2 + ∑ j, X (some j) ^ 2)

noncomputable def Frame.chartP (o : Option (Fin (m + 2))) : MvPolynomial (Option (Fin m)) ℂ :=
  C (eO o + F.rho o) + C (F.w o) * kapP m + C (F.fE o) * X none + ∑ j, C (F.f j o) * X (some j)

theorem eval_kapP (v : Option (Fin m) → ℂ) : eval v (kapP m) = kap v := by
  simp [kapP, kap]; ring

theorem Frame.eval_chartP (v : Option (Fin m) → ℂ) :
    (fun o => eval v (F.chartP o)) = F.chart v := by
  funext o
  simp only [Frame.chartP, map_add, map_mul, map_sum, eval_C, eval_X, eval_kapP]
  cases o with
  | none => simp [F.chart_none, eO, Frame.rho, Frame.w, Frame.fE, Frame.f]
  | some p =>
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [F.chart_zero, eO, Frame.rho, Frame.w, Frame.fE, Frame.f]; ring
    · rw [F.chart_succ, Fin.sum_univ_succ]
      simp only [eO, Frame.rho, Frame.w, Frame.fE, Frame.f, Frame.alpha, Option.elim,
        Fin.cons_succ, Fin.cons_zero]
      have : ∀ j : Fin m, (F.β j.succ i : ℂ) * v (some j) = v (some j) * F.β j.succ i :=
        fun j => mul_comm _ _
      rw [sum_congr rfl fun j _ => this j]
      simp; ring

theorem pderiv_none_kapP : pderiv none (kapP m) = C (-1 / 2) * X none := by
  classical
  rw [kapP, pderiv_C_mul, map_add, map_neg, map_sum, pderiv_pow, pderiv_X_self,
    sum_eq_zero (fun j _ => by rw [pderiv_pow, pderiv_X_of_ne (by simp)]; simp)]
  rw [show (-1 / 2 : ℂ) = (1 / 4) * (-2) by norm_num, C_mul]
  simp [show (C (-2 : ℂ) : MvPolynomial (Option (Fin m)) ℂ) = -2 by simp [map_ofNat]]
  ring

theorem pderiv_some_kapP (j : Fin m) : pderiv (some j) (kapP m) = C (1 / 2) * X (some j) := by
  classical
  rw [kapP, pderiv_C_mul, map_add, map_neg, map_sum, pderiv_pow, pderiv_X_of_ne (by simp),
    sum_eq_single j (fun k _ hk => by
      rw [pderiv_pow, pderiv_X_of_ne (by simpa using hk)]; simp) (by simp),
    pderiv_pow, pderiv_X_self]
  rw [show (1 / 2 : ℂ) = (1 / 4) * 2 by norm_num, C_mul]
  simp [show (C (2 : ℂ) : MvPolynomial (Option (Fin m)) ℂ) = 2 by simp [map_ofNat]]
  ring

theorem Frame.pderiv_none_chartP (o : Option (Fin (m + 2))) :
    pderiv none (F.chartP o) = C (F.w o * (-1 / 2)) * X none + C (F.fE o) := by
  classical
  rw [Frame.chartP, map_add, map_add, map_add, pderiv_C, pderiv_C_mul, pderiv_none_kapP,
    pderiv_C_mul, pderiv_X_self, map_sum,
    sum_eq_zero (fun j _ => by rw [pderiv_C_mul, pderiv_X_of_ne (by simp)]; simp), C_mul]
  ring

theorem Frame.pderiv_some_chartP (j : Fin m) (o : Option (Fin (m + 2))) :
    pderiv (some j) (F.chartP o) = C (F.w o * (1 / 2)) * X (some j) + C (F.f j o) := by
  classical
  rw [Frame.chartP, map_add, map_add, map_add, pderiv_C, pderiv_C_mul, pderiv_some_kapP,
    pderiv_C_mul, pderiv_X_of_ne (by simp), map_sum,
    sum_eq_single j (fun k _ hk => by
      rw [pderiv_C_mul, pderiv_X_of_ne (by simpa using hk)]; simp) (by simp),
    pderiv_C_mul, pderiv_X_self, C_mul]
  ring

theorem Frame.tangent_none (v : Option (Fin m) → ℂ) :
    (fun o => eval v (pderiv none (F.chartP o))) = F.fE + (-(v none) / 2) • F.w := by
  funext o; rw [F.pderiv_none_chartP]; simp; ring

theorem Frame.tangent_some (v : Option (Fin m) → ℂ) (j : Fin m) :
    (fun o => eval v (pderiv (some j) (F.chartP o))) = F.f j + (v (some j) / 2) • F.w := by
  funext o; rw [F.pderiv_some_chartP]; simp; ring

theorem Frame.second_none (v : Option (Fin m) → ℂ) :
    (fun o => eval v (pderiv none (pderiv none (F.chartP o)))) = (-1 / 2 : ℂ) • F.w := by
  funext o; rw [F.pderiv_none_chartP, map_add, pderiv_C, pderiv_C_mul, pderiv_X_self]; simp; ring

theorem Frame.second_some (v : Option (Fin m) → ℂ) (j : Fin m) :
    (fun o => eval v (pderiv (some j) (pderiv (some j) (F.chartP o)))) = (1 / 2 : ℂ) • F.w := by
  funext o; rw [F.pderiv_some_chartP, map_add, pderiv_C, pderiv_C_mul, pderiv_X_self]; simp; ring

/-- The displacement `v₀ E + ∑ⱼ vⱼ fⱼ` in `ℂ^D`. -/
noncomputable def Frame.disp (v : Option (Fin m) → ℂ) : Option (Fin (m + 2)) → ℂ :=
  v none • F.fE + ∑ j, v (some j) • F.f j

theorem D1_sum {σ ι : Type*} [Fintype σ] [Fintype ι] (g : MvPolynomial σ ℂ) (v : σ → ℂ)
    (x : ι → σ → ℂ) : D1 g v (∑ j, x j) = ∑ j, D1 g v (x j) := by
  simp only [D1, Finset.sum_apply, sum_mul]
  rw [sum_comm]

theorem D2_sum_left {σ ι : Type*} [Fintype σ] [Fintype ι] (g : MvPolynomial σ ℂ) (v z : σ → ℂ)
    (x : ι → σ → ℂ) : D2 g v (∑ j, x j) z = ∑ j, D2 g v (x j) z := by
  simp only [D2, Finset.sum_apply, sum_mul]
  rw [sum_comm]
  rw [sum_congr rfl fun i _ => sum_comm]
  rw [sum_comm]
  rw [sum_congr rfl fun i _ => sum_comm]

theorem Frame.chart_null (v : Option (Fin m) → ℂ)
    (hv : -(v none) ^ 2 + ∑ j, v (some j) ^ 2 = 0) :
    F.chart v = eO + F.rho + F.disp v := by
  rw [← F.eval_chartP]
  funext o
  have hk : kap v = 0 := by rw [kap, hv, zero_div]
  simp only [Frame.chartP, map_add, map_mul, map_sum, eval_C, eval_X, eval_kapP, hk, Frame.disp]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_zero, add_zero]
  rw [mul_comm (F.fE o), add_assoc]
  congr 2
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem Frame.complete_D2 (P : MvPolynomial (Option (Fin (m + 2))) ℂ)
    (x : Option (Fin (m + 2)) → ℂ) :
    ∑ j, D2 P x (F.f j) (F.f j) - D2 P x F.fE F.fE + D2 P x F.rho F.rho =
      ∑ j, eval x (pderiv (some j) (pderiv (some j) P)) := by
  classical
  have : ∑ j, D2 P x (F.f j) (F.f j) - D2 P x F.fE F.fE + D2 P x F.rho F.rho =
      ∑ p, ∑ q, (∑ j, F.f j p * F.f j q - F.fE p * F.fE q + F.rho p * F.rho q) *
        eval x (pderiv p (pderiv q P)) := by
    simp only [D2, add_mul, sub_mul, sum_mul, sum_add_distrib, sum_sub_distrib]
    congr 2
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_comm
  rw [this]
  simp only [F.complete]
  rw [Fintype.sum_option]
  simp only [ne_eq, not_true_eq_false, and_false, if_false, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (some j)]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb h.1.symm), zero_mul]
  · simp

theorem Frame.complete_D1 (P : MvPolynomial (Option (Fin (m + 2))) ℂ)
    (x u : Option (Fin (m + 2)) → ℂ) :
    ∑ j, (∑ p, F.f j p * u p) * D1 P x (F.f j) - (∑ p, F.fE p * u p) * D1 P x F.fE
      + (∑ p, F.rho p * u p) * D1 P x F.rho = D1 P x (spat u) := by
  classical
  have : ∑ j, (∑ p, F.f j p * u p) * D1 P x (F.f j) - (∑ p, F.fE p * u p) * D1 P x F.fE
      + (∑ p, F.rho p * u p) * D1 P x F.rho =
      ∑ p, ∑ q, (∑ j, F.f j p * F.f j q - F.fE p * F.fE q + F.rho p * F.rho q) *
        (u p * eval x (pderiv q P)) := by
    have e : ∀ y : Option (Fin (m + 2)) → ℂ, (∑ p, y p * u p) * D1 P x y =
        ∑ p, ∑ q, y p * y q * (u p * eval x (pderiv q P)) := by
      intro y
      rw [D1, sum_mul_sum]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    simp only [e, add_mul, sub_mul, sum_mul, sum_add_distrib, sum_sub_distrib]
    congr 2
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_comm
  rw [this, D1_spat]
  simp only [F.complete]
  rw [Fintype.sum_option]
  simp only [ne_eq, not_true_eq_false, and_false, if_false, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (some j)]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb h.1.symm), zero_mul]
  · simp

end LeeYang
