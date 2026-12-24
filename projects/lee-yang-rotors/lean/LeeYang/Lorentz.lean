import LeeYang.PolyCalc
import LeeYang.FrameExists
import LeeYang.FlatNull
import LeeYang.FlatVertex
import LeeYang.LemTube

/-! Lemmas 3.4 and 3.5 in the form of the paper: the chart at any point `σ` of the hyperboloid, and
any orthonormal basis of `T = σ^⊥`. -/

open MvPolynomial Finset Challenge

namespace LeeYang

variable {m : ℕ}

/-! ### The Lorentzian form -/

section form
variable {R : Type} [CommRing R]

theorem lor_comm (x y : Fin (m + 2) → R) : lor x y = lor y x := by simp only [lor, mul_comm]

theorem lor_add (x x' y : Fin (m + 2) → R) : lor (x + x') y = lor x y + lor x' y := by
  simp only [lor, Pi.add_apply, add_mul, sum_add_distrib]; ring

theorem lor_smul (c : R) (x y : Fin (m + 2) → R) : lor (c • x) y = c * lor x y := by
  simp only [lor, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]; ring

theorem lor_sum {ι : Type*} (s : Finset ι) (x : ι → Fin (m + 2) → R) (y : Fin (m + 2) → R) :
    lor (∑ j ∈ s, x j) y = ∑ j ∈ s, lor (x j) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lor]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, lor_add, ih]

/-- `u₀ e₀ + ∑ⱼ uⱼ eⱼ`. -/
def comb (e : Fin (m + 1) → Fin (m + 2) → R) (u : Option (Fin m) → R) : Fin (m + 2) → R :=
  u none • e 0 + ∑ j : Fin m, u (some j) • e j.succ

theorem lor_comb (e : Fin (m + 1) → Fin (m + 2) → R) (u : Option (Fin m) → R) (y : Fin (m + 2) → R) :
    lor (comb e u) y = u none * lor (e 0) y + ∑ j : Fin m, u (some j) * lor (e j.succ) y := by
  simp only [comb, lor_add, lor_smul, lor_sum]

/-- Orthonormality. -/
def Ortho (e : Fin (m + 1) → Fin (m + 2) → R) : Prop :=
  ∀ a b, lor (e a) (e b) = if a = b then (if a = 0 then -1 else 1) else 0

theorem lor_comb_self {e : Fin (m + 1) → Fin (m + 2) → R} (he : Ortho e) (u : Option (Fin m) → R) :
    lor (comb e u) (comb e u) = -u none ^ 2 + ∑ j : Fin m, u (some j) ^ 2 := by
  have h0 : lor (e 0) (comb e u) = -u none := by
    rw [lor_comm, lor_comb]; simp [he _ _, Fin.succ_ne_zero]
  have h1 : ∀ j : Fin m, lor (e j.succ) (comb e u) = u (some j) := fun j => by
    rw [lor_comm, lor_comb]; simp [he _ _, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  rw [lor_comb, h0]; simp only [h1]; simp only [_root_.pow_two]; ring

end form

theorem lor_cx (x y : Fin (m + 2) → ℝ) : lor (cx x) (cx y) = ((lor x y : ℝ) : ℂ) := by simp [lor, cx]

theorem mem_Vplus {y : Fin (m + 2) → ℝ} : y ∈ Vplus m ↔ 0 < y 0 ∧ lor y y < 0 := by
  have h : lor y y = -y 0 ^ 2 + ∑ i : Fin (m + 1), y i.succ ^ 2 := by simp only [lor, _root_.pow_two]
  have h0 : 0 ≤ ∑ i : Fin (m + 1), y i.succ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h]
  show Real.sqrt _ < _ ↔ _
  constructor
  · intro h1
    have h2 := (Real.sqrt_nonneg _).trans_lt h1
    exact ⟨h2, by linarith [(Real.sqrt_lt' h2).1 h1]⟩
  · exact fun h1 => (Real.sqrt_lt' h1.1).2 (by linarith [h1.2])

theorem lor_neg_of_cone {y z : Fin (m + 2) → ℝ} (h0 : 0 < y 0) (hy : lor y y ≤ 0) (hz : z ∈ Vplus m) :
    lor y z < 0 := by
  obtain ⟨hz0, hz1⟩ := mem_Vplus.1 hz
  simp only [lor, ← _root_.pow_two] at hy hz1
  have h := (abs_lt.1 (cs_cone_lt (u := fun i : Fin (m + 1) => z i.succ) (v := fun i => y i.succ) hz0 h0
    (by linarith) (by linarith))).2
  have h1 : ∑ i : Fin (m + 1), y i.succ * z i.succ = ∑ i : Fin (m + 1), z i.succ * y i.succ :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [lor, h1]; linarith [mul_comm (y 0) (z 0)]

theorem mem_Vplus_of_lor {y z : Fin (m + 2) → ℝ} (hz : z ∈ Vplus m) (hy : lor y y < 0) (h : lor y z < 0) :
    y ∈ Vplus m := by
  refine mem_Vplus.2 ⟨?_, hy⟩
  by_contra h0
  have h1 : y 0 ≠ 0 := by
    intro h1
    have : 0 ≤ lor y y := by
      rw [lor, h1]; simpa using sum_nonneg fun (i : Fin (m + 1)) _ => mul_self_nonneg (y i.succ)
    linarith
  have h2 : lor ((-1 : ℝ) • y) ((-1 : ℝ) • y) = lor y y := by
    rw [lor_smul, lor_comm, lor_smul]; ring
  have h3 := lor_neg_of_cone (y := (-1 : ℝ) • y) (z := z)
    (by simpa using lt_of_le_of_ne (not_lt.1 h0) h1) (by rw [h2]; exact hy.le) hz
  rw [lor_smul] at h3; linarith

/-! ### Orthonormal bases of `σ^⊥` -/

variable {σ : Fin (m + 2) → ℝ} {e : Fin (m + 1) → Fin (m + 2) → ℝ}

/-- Completeness of an orthonormal basis of `T` together with `σ`. -/
theorem complete (hσ : lor σ σ = 1) (he : IsBasis σ e) (p q : Fin (m + 2)) :
    -(e 0 p * e 0 q) + ∑ j : Fin m, e j.succ p * e j.succ q + σ p * σ q =
      if p = q then (if p = 0 then -1 else 1) else 0 := by
  classical
  let η : Fin (m + 2) → ℝ := fun p => if p = 0 then -1 else 1
  let η' : Fin (m + 2) → ℝ := Fin.lastCases 1 fun a : Fin (m + 1) => if a = 0 then -1 else 1
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun k => Fin.lastCases (motive := fun _ => Fin (m + 2) → ℝ) σ e k
  have hBl : B (Fin.last _) = σ := by simp [B]
  have hBc : ∀ a : Fin (m + 1), B a.castSucc = e a := fun a => by simp [B]
  have hη : ∀ p, η p * η p = 1 := fun p => by simp only [η]; split_ifs <;> norm_num
  have hη' : ∀ i, η' i * η' i = 1 := fun i => by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp [η']
    · simp only [η', Fin.lastCases_castSucc]; split_ifs <;> norm_num
  have hL : ∀ x y : Fin (m + 2) → ℝ, ∑ p, x p * η p * y p = lor x y := fun x y => by
    rw [Fin.sum_univ_succ, lor]; simp [η, Fin.succ_ne_zero]
  have hBB : ∀ i j, lor (B i) (B j) = if i = j then η' i else 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp [hBl, hσ, η']
    · rw [hBl, hBc, lor_comm, he.1 b, if_neg (Fin.castSucc_lt_last b).ne']
    · rw [hBl, hBc, he.1 a, if_neg (Fin.castSucc_lt_last a).ne]
    · rw [hBc, hBc, he.2.1 a b]; simp [η', Fin.castSucc_inj]
  have h1 : (Matrix.of fun i p => η' i * B i p * η p) * B.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply, mul_assoc, ← mul_sum]
    simp only [← mul_assoc]
    rw [hL, hBB]; split_ifs with h
    · exact hη' i
    · ring
  have h1' : B.transpose * (Matrix.of fun i p => η' i * B i p * η p) = 1 := mul_eq_one_comm.1 h1
  have h2 := congrFun (congrFun h1' p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simp only [Matrix.of_apply, Matrix.transpose_apply] at h2
  have h3 : (∑ i, η' i * B i p * B i q) = if p = q then η p else 0 := by
    have : (∑ i, η' i * B i p * B i q) = (∑ i, B i p * (η' i * B i q * η q)) * η q := by
      rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
      linear_combination -(η' i * B i p * B i q) * hη q
    rw [this, h2]; split_ifs with h
    · rw [h, one_mul]
    · ring
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at h3
  rw [hBl] at h3
  simp only [hBc] at h3
  simp only [η', Fin.lastCases_castSucc, Fin.lastCases_last, Fin.succ_ne_zero, if_true, if_false, one_mul] at h3
  rw [← h3]; ring

/-- The basis in `ℂ^D`. -/
def cxB (e : Fin (m + 1) → Fin (m + 2) → ℝ) : Fin (m + 1) → Fin (m + 2) → ℂ := fun a => cx (e a)

theorem ortho_cx (he : IsBasis σ e) : Ortho (cxB e) := by
  intro a b
  rw [cxB, cxB, lor_cx, he.2.1 a b]; split_ifs <;> simp

/-- Coordinates of a vector of `T_ℂ`. -/
def coords (e : Fin (m + 1) → Fin (m + 2) → ℝ) (v : Fin (m + 2) → ℂ) : Option (Fin m) → ℂ :=
  fun o => o.elim (-lor v (cx (e 0))) fun j => lor v (cx (e j.succ))

theorem comb_coords (hσ : lor σ σ = 1) (he : IsBasis σ e) {v : Fin (m + 2) → ℂ} (hv : lor v (cx σ) = 0) :
    comb (cxB e) (coords e v) = v := by
  have hc : ∀ p q, -((e 0 p : ℂ) * e 0 q) + ∑ j : Fin m, (e j.succ p : ℂ) * e j.succ q + σ p * σ q =
      if p = q then (if p = 0 then -1 else 1) else 0 := by
    intro p q
    have := congrArg (fun t : ℝ => (t : ℂ)) (complete hσ he p q)
    push_cast at this
    rw [this]; split_ifs <;> simp
  let η : Fin (m + 2) → ℂ := fun p => if p = 0 then -1 else 1
  have hL : ∀ x : Fin (m + 2) → ℂ, lor v x = ∑ q, η q * v q * x q := fun x => by
    rw [Fin.sum_univ_succ, lor]; simp [η, Fin.succ_ne_zero]
  funext p
  have h1 : comb (cxB e) (coords e v) p = comb (cxB e) (coords e v) p + lor v (cx σ) * σ p := by rw [hv]; ring
  rw [h1]
  simp only [comb, coords, Option.elim, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hL, cxB, cx]
  have h2 : ∑ q, η q * v q * (-((e 0 p : ℂ) * e 0 q) + ∑ j : Fin m, (e j.succ p : ℂ) * e j.succ q + σ p * σ q) =
      v p := by
    simp only [hc, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    simp only [η]; split_ifs <;> ring
  rw [← h2]
  simp only [mul_add, sum_add_distrib, mul_sum, sum_mul, neg_mul, ← sum_neg_distrib]
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · exact sum_congr rfl fun q _ => by ring
  · exact sum_congr rfl fun q _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun q _ => by ring

theorem lor_comb_sigma (he : IsBasis σ e) (u : Option (Fin m) → ℂ) : lor (comb (cxB e) u) (cx σ) = 0 := by
  rw [lor_comb]; simp [cxB, lor_cx, he.1]

theorem comb_re (u : Option (Fin m) → ℂ) :
    (fun j => (comb (cxB e) u j).re) = comb e fun a => (u a).re := by
  funext p; simp [comb, cxB, cx]

theorem comb_im (u : Option (Fin m) → ℂ) :
    (fun j => (comb (cxB e) u j).im) = comb e fun a => (u a).im := by
  funext p; simp [comb, cxB, cx]

theorem mem_flatTube (he : IsBasis σ e) (u : Option (Fin m) → ℂ) :
    comb (cxB e) u ∈ flatTube σ ↔ u ∈ Tube m := by
  have hr : ∀ x : Option (Fin m) → ℝ, lor (comb e x) σ = 0 := fun x => by rw [lor_comb]; simp [he.1]
  have h0 : ∀ x : Option (Fin m) → ℝ, lor (comb e x) (e 0) = -x none := fun x => by
    rw [lor_comb]; simp [he.2.1, Fin.succ_ne_zero]
  simp only [flatTube, Set.mem_setOf_eq, comb_re, comb_im, hr, true_and, Tube]
  have h1 := lor_comb_self (e := e) he.2.1 fun a => (u a).im
  constructor
  · intro h
    have h2 := lor_neg_of_cone (mem_Vplus.1 h).1 (mem_Vplus.1 h).2.le he.2.2
    rw [h0] at h2
    exact ⟨by linarith, by have := (mem_Vplus.1 h).2; rw [h1] at this; linarith⟩
  · rintro ⟨h2, h3⟩
    exact mem_Vplus_of_lor he.2.2 (by rw [h1]; linarith) (by rw [h0]; linarith)

/-! ### Polynomials in the coordinates of a basis -/

/-- The polynomial `G` in the coordinates of the basis `e`. -/
noncomputable def pullB (e : Fin (m + 1) → Fin (m + 2) → ℝ) (G : MvPolynomial (Fin (m + 2)) ℂ) :
    MvPolynomial (Option (Fin m)) ℂ :=
  aeval (fun p => C (e 0 p : ℂ) * X none + ∑ j : Fin m, C (e j.succ p : ℂ) * X (some j)) G

theorem eval_pullB (G : MvPolynomial (Fin (m + 2)) ℂ) (u : Option (Fin m) → ℂ) :
    eval u (pullB e G) = eval (comb (cxB e) u) G := by
  rw [pullB, eval_aeval_mv]
  congr 2; funext p
  simp [comb, cxB, cx, mul_comm]

theorem comb_line (u w : Option (Fin m) → ℂ) (t : ℂ) :
    comb (cxB e) (u + t • w) = comb (cxB e) u + t • comb (cxB e) w := by
  simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib, smul_add, smul_sum]
  abel

theorem D1_pullB (G : MvPolynomial (Fin (m + 2)) ℂ) (u w : Option (Fin m) → ℂ) :
    D1 (pullB e G) u w = D1 G (comb (cxB e) u) (comb (cxB e) w) := by
  rw [← deriv_line, ← deriv_line]; simp only [eval_pullB, comb_line]

theorem D2_pullB (G : MvPolynomial (Fin (m + 2)) ℂ) (u w : Option (Fin m) → ℂ) :
    D2 (pullB e G) u w w = D2 G (comb (cxB e) u) (comb (cxB e) w) (comb (cxB e) w) := by
  rw [← deriv2_line, ← deriv2_line]; simp only [eval_pullB, comb_line]

theorem comb_none : comb (cxB e) (Pi.single none 1) = cx (e 0) := by simp [comb, cxB]

theorem comb_some (j : Fin m) : comb (cxB e) (Pi.single (some j) 1) = cx (e j.succ) := by
  simp [comb, cxB, Pi.single_apply]

theorem wave_eq (G : MvPolynomial (Fin (m + 2)) ℂ) (v : Fin (m + 2) → ℂ) :
    wave e (fun v => eval v G) v =
      -D2 G v (cx (e 0)) (cx (e 0)) + ∑ j : Fin m, D2 G v (cx (e j.succ)) (cx (e j.succ)) := by
  simp only [wave, deriv2_line]

theorem wave_comb (G : MvPolynomial (Fin (m + 2)) ℂ) (u : Option (Fin m) → ℂ) :
    wave e (fun v => eval v G) (comb (cxB e) u) = eval u (box (pullB e G)) := by
  classical
  rw [wave_eq]
  simp only [box, map_add, map_neg, map_sum, ← D2_single, D2_pullB, comb_none, comb_some]

/-- The wave operator does not depend on the orthonormal basis. -/
theorem wave_indep {e' : Fin (m + 1) → Fin (m + 2) → ℝ} (hσ : lor σ σ = 1) (he : IsBasis σ e)
    (he' : IsBasis σ e') (G : MvPolynomial (Fin (m + 2)) ℂ) (v : Fin (m + 2) → ℂ) :
    wave e (fun v => eval v G) v = wave e' (fun v => eval v G) v := by
  have key : ∀ e : Fin (m + 1) → Fin (m + 2) → ℝ, IsBasis σ e → wave e (fun v => eval v G) v =
      ∑ p, ∑ q, (((if p = q then (if p = 0 then -1 else 1) else 0 : ℝ) - σ p * σ q : ℝ) : ℂ) *
        eval v (pderiv p (pderiv q G)) := by
    intro e he
    rw [wave_eq]
    simp only [D2, ← sum_neg_distrib]
    rw [sum_comm (s := (univ : Finset (Fin m))), ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin m))), ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← complete hσ he p q, ← sum_mul, ← neg_mul, ← add_mul]
    congr 1; simp [cx]
  rw [key e he, key e' he']

/-! ### The basis of a frame -/

/-- The basis `(r, a β₀), (0, β₁), …` of `T` at `σ = (a, r β₀)`. -/
def Frame.basis (F : Frame m) : Fin (m + 1) → Fin (m + 2) → ℝ :=
  Fin.cons (Fin.cons F.r fun i => F.a * F.β 0 i) fun j => Fin.cons 0 fun i => F.β j.succ i

theorem Frame.isBasis (F : Frame m) (h0 : F.a = σ 0) (h1 : ∀ i, F.r * F.β 0 i = σ (Fin.succ i)) :
    IsBasis σ F.basis := by
  have hs : ∀ (c d : ℝ) k l, ∑ i, c * F.β k i * (d * F.β l i) = c * d * if k = l then 1 else 0 := by
    intro c d k l
    rw [← F.row, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hs' : ∀ (d : ℝ) k l, ∑ i, F.β k i * (d * F.β l i) = d * if k = l then 1 else 0 := by
    intro d k l; simpa using hs 1 d k l
  have hs'' : ∀ (c : ℝ) k l, ∑ i, c * F.β k i * F.β l i = c * if k = l then 1 else 0 := by
    intro c k l; simpa using hs c 1 k l
  refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Frame.basis, lor, Fin.cons_zero, Fin.cons_succ, ← h0, ← h1, hs]; simp; ring
    · simp only [Frame.basis, lor, Fin.cons_zero, Fin.cons_succ, ← h0, ← h1, hs', Fin.succ_ne_zero]; simp
  · refine Fin.cases ?_ (fun j => ?_) a <;> refine Fin.cases ?_ (fun k => ?_) b
    · simp only [Frame.basis, lor, Fin.cons_zero, Fin.cons_succ, hs]
      simp only [if_true]; linarith [F.hr]
    · simp only [Frame.basis, lor, Fin.cons_zero, Fin.cons_succ, hs'', (Fin.succ_ne_zero k).symm]; simp
    · simp only [Frame.basis, lor, Fin.cons_zero, Fin.cons_succ, hs', Fin.succ_ne_zero]; simp
    · simp only [Frame.basis, lor, Fin.cons_zero, Fin.cons_succ, F.row, Fin.succ_ne_zero, Fin.succ_inj]; simp
  · refine mem_Vplus.2 ⟨by simpa [Frame.basis] using F.r_pos, ?_⟩
    simp only [Frame.basis, lor, Fin.cons_zero, Fin.cons_succ, hs]
    simp only [if_true]; linarith [F.hr]

theorem exists_frame_at (hσ : lor σ σ = 1) :
    ∃ F : Frame m, F.a = σ 0 ∧ ∀ i, F.r * F.β 0 i = σ (Fin.succ i) :=
  exists_frame (σ 0) (fun i => σ i.succ) (by simp only [lor, ← _root_.pow_two] at hσ; linarith)

/-- The chart of a frame is the chart of the paper. -/
theorem Frame.chart_eq (F : Frame m) (h0 : F.a = σ 0) (h1 : ∀ i, F.r * F.β 0 i = σ (Fin.succ i))
    (u : Option (Fin m) → ℂ) :
    F.chart u = fun o => o.elim (Y₀ (comb (cxB F.basis) u)) (Y σ (comb (cxB F.basis) u)) := by
  have hk : lor (comb (cxB F.basis) u) (comb (cxB F.basis) u) / 4 = kap u := by
    rw [lor_comb_self (ortho_cx (F.isBasis h0 h1))]; rfl
  funext o
  cases o with
  | none => simp only [F.chart_none, Option.elim, Y₀, hk]
  | some p =>
    simp only [Option.elim, Y, hk]
    refine Fin.cases ?_ (fun i => ?_) p
    · rw [F.chart_zero]
      simp [iota, comb, cxB, cx, Frame.basis, h0]
    · rw [F.chart_succ, Fin.sum_univ_succ]
      have h1' : (F.r : ℂ) * F.β 0 i = σ i.succ := by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) (h1 i)
      simp [iota, comb, cxB, cx, Frame.basis, Frame.alpha, ← h1']; ring

/-! ### Lemma 3.4 -/

theorem lem_3_4_a (hσ : lor σ σ = 1) {v : Fin (m + 2) → ℂ} (hv : v ∈ flatTube σ) :
    Y₀ v ≠ 0 ∧ (fun j => Y σ v j / Y₀ v) ∈ Dom m := by
  obtain ⟨F, h0, h1⟩ := exists_frame_at hσ
  have he := F.isBasis h0 h1
  have hvσ : lor v (cx σ) = 0 := by
    have h2 : ∀ z : ℂ, z.re = 0 → z.im = 0 → z = 0 := fun z h h' => Complex.ext h h'
    apply h2
    · rw [← hv.1]; simp [lor, cx]
    · rw [← hv.2.1]; simp [lor, cx]
  obtain ⟨u, rfl⟩ : ∃ u, v = comb (cxB F.basis) u := ⟨_, (comb_coords hσ he hvσ).symm⟩
  have hu := (mem_flatTube he u).1 hv
  have hx := F.chart_eq h0 h1 u
  have hn : Y₀ (comb (cxB F.basis) u) = F.chart u none := by rw [hx]; rfl
  have hs : ∀ j, Y σ (comb (cxB F.basis) u) j = F.chart u (some j) := fun j => by rw [hx]; rfl
  simp only [hn, hs]
  have hre := F.chart_re u hu
  have hnz : F.chart u none ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hsq : ∑ j, (F.chart u (some j) / F.chart u none) ^ 2 = 1 := by
    simp only [div_pow, ← sum_div]
    rw [Fin.sum_univ_succ, F.chart_cone, div_self (pow_ne_zero 2 hnz)]
  refine ⟨hnz, mem_Dom.2 ⟨hsq, (mem_Omega_iff _).2 ⟨?_, ?_⟩⟩⟩
  · have hp : 0 < Complex.normSq (F.chart u none) := Complex.normSq_pos.2 hnz
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ hp
    simpa [Complex.mul_re] using hre
  · have h3 := sphere_norms _ hsq
    have h4 := F.chart_norm u
    have hp : 0 < ‖F.chart u none‖ ^ 2 := by positivity
    simp only [norm_div, div_pow, ← sum_div] at h3
    have h5 : (∑ i : Fin (m + 1), ‖F.chart u (some i.succ)‖ ^ 2) / ‖F.chart u none‖ ^ 2 -
        (1 + ‖F.chart u (some 0)‖ ^ 2 / ‖F.chart u none‖ ^ 2) < 0 := by
      rw [show ∀ a b c : ℝ, 0 < c → a / c - (1 + b / c) = (a - (c + b)) / c from
        fun a b c hc => by field_simp] <;> [skip; exact hp]
      exact div_neg_of_neg_of_pos (by linarith [hu.2]) hp
    linarith

theorem lem_3_4_b (s : Fin (m + 2) → ℂ) (h1 : Challenge.dot s s = 1)
    (h2 : (s 0).re = Real.sqrt (∑ i : Fin (m + 1), (s i.succ).im ^ 2)) :
    ∃ σ y : Fin (m + 2) → ℝ, s = iota (cx σ + Complex.I • cx y) ∧ lor σ σ = 1 ∧ lor y σ = 0 ∧ 0 ≤ y 0 ∧
      lor y y = 0 ∧ Y₀ (Complex.I • cx y) = 1 ∧ Y σ (Complex.I • cx y) = s := by
  let σ : Fin (m + 2) → ℝ := Fin.cons (-(s 0).im) fun i => (s i.succ).re
  let y : Fin (m + 2) → ℝ := Fin.cons (s 0).re fun i => (s i.succ).im
  have hs : s = iota (cx σ + Complex.I • cx y) := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · apply Complex.ext <;> simp [iota, σ, y, cx]
    · apply Complex.ext <;> simp [iota, σ, y, cx]
  have hyy : lor y y = 0 := by
    have h3 : (s 0).re ^ 2 = ∑ i : Fin (m + 1), (s i.succ).im ^ 2 := by
      rw [h2, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [lor, y, Fin.cons_zero, Fin.cons_succ, ← _root_.pow_two]; linarith
  rw [Challenge.dot, Fin.sum_univ_succ] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, sum_sub_distrib, Complex.one_re] at hre
  simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, sum_add_distrib, Complex.one_im] at him
  have hκ : lor (Complex.I • cx y) (Complex.I • cx y) = 0 := by
    rw [lor_smul, lor_comm, lor_smul, lor_cx, hyy]; simp
  refine ⟨σ, y, hs, ?_, ?_, ?_, hyy, by rw [Y₀, hκ]; simp, by rw [Y, hκ, hs]; simp⟩
  · simp only [lor, y, Fin.cons_zero, Fin.cons_succ] at hyy
    simp only [lor, σ, Fin.cons_zero, Fin.cons_succ]; linarith
  · have h4 : ∑ i : Fin (m + 1), (s i.succ).re * (s i.succ).im = ∑ i : Fin (m + 1), (s i.succ).im * (s i.succ).re :=
      sum_congr rfl fun i _ => mul_comm _ _
    simp only [lor, σ, y, Fin.cons_zero, Fin.cons_succ]; linarith
  · show 0 ≤ (s 0).re
    rw [h2]; exact Real.sqrt_nonneg _

/-- `g(v) = P(Y₀(v), Y(v))` is a polynomial on `ℂ^D`. -/
theorem exists_gpoly (σ : Fin (m + 2) → ℝ) (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    ∃ G : MvPolynomial (Fin (m + 2)) ℂ, gfun σ P = fun v => eval v G := by
  let κ : MvPolynomial (Fin (m + 2)) ℂ := C (1 / 4) * lor X X
  have hκ : ∀ v, eval v κ = lor v v / 4 := fun v => by simp [κ, lor]; ring
  refine ⟨aeval (fun o : Option (Fin (m + 2)) => o.elim (1 + κ)
    (Fin.cons (C (-Complex.I) * ((1 - κ) * C (σ 0 : ℂ) + X 0))
      fun i => (1 - κ) * C (σ i.succ : ℂ) + X i.succ)) P, funext fun v => ?_⟩
  rw [eval_aeval_mv, gfun]
  congr 2; funext o
  cases o with
  | none => simp only [Option.elim, map_add, map_one, hκ, Y₀]
  | some p =>
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [hκ, Y, iota, cx]
    · simp [hκ, Y, iota, cx]

theorem lem_3_4_c {N : ℕ} {P : MvPolynomial (Option (Fin (m + 2))) ℂ} (hP : P.IsHomogeneous N)
    (hσ : lor σ σ = 1) (he : IsBasis σ e) {v : Fin (m + 2) → ℂ} (hv : lor v (cx σ) = 0) (hvv : lor v v = 0)
    (h0 : gfun σ P v = 0) (hd : ddir (gfun σ P) v v = 0) : wave e (gfun σ P) v = gfun σ (lap P) v := by
  obtain ⟨F, hF0, hF1⟩ := exists_frame_at hσ
  have hf := F.isBasis hF0 hF1
  obtain ⟨u, rfl⟩ : ∃ u, v = comb (cxB F.basis) u := ⟨_, (comb_coords hσ hf hv).symm⟩
  obtain ⟨G, hG⟩ := exists_gpoly σ P
  have hc : ∀ (Q : MvPolynomial (Option (Fin (m + 2))) ℂ) u,
      gfun σ Q (comb (cxB F.basis) u) = eval (F.chart u) Q := fun Q u => by rw [F.chart_eq hF0 hF1]; rfl
  have hpull : pullB F.basis G = F.pullF P := MvPolynomial.funext fun u => by
    rw [eval_pullB, F.eval_pullF, ← hc, hG]
  rw [lor_comb_self (ortho_cx hf)] at hvv
  have hrad : D1 (F.pullF P) u u = 0 := by
    rw [← hpull, D1_pullB, ← deriv_line]
    rw [hG] at hd; exact hd
  rw [hG, wave_indep hσ he hf, wave_comb, hpull, hc]
  exact F.box_eq hP u hvv (by rw [← hc]; exact h0) (by rw [← F.radial P u hvv]; exact hrad)

theorem lem_3_4 : Lem_3_4 := fun _ => ⟨fun _ hσ _ hv => lem_3_4_a hσ hv, lem_3_4_b,
  fun _ _ hP _ hσ _ he _ hv hvv h0 hd => lem_3_4_c hP hσ he hv hvv h0 hd⟩

/-! ### Lemma 3.5 -/

theorem lem_3_5 : Lem_3_5 := by
  intro m σ hσ G hG y hyσ hy0 hyy g v' h0 hd
  obtain ⟨F, hF0, hF1⟩ := exists_frame_at hσ
  refine ⟨⟨F.basis, F.isBasis hF0 hF1⟩, fun e he => ?_⟩
  have hz : ∀ u ∈ Tube m, eval u (pullB e G) ≠ 0 := fun u hu => by
    rw [eval_pullB]; exact hG _ ((mem_flatTube he u).2 hu)
  have hv'σ : lor v' (cx σ) = 0 := by rw [lor_smul, lor_cx, hyσ]; simp
  set u := coords e v' with hu
  have huv : comb (cxB e) u = v' := comb_coords hσ he hv'σ
  let x : Option (Fin m) → ℝ := fun o => o.elim (-lor y (e 0)) fun j => lor y (e j.succ)
  have hux : u = fun a => Complex.I * x a := by
    funext a
    cases a <;> simp [hu, coords, x, v', lor_smul, lor_cx]
  have hxx : -x none ^ 2 + ∑ j, x (some j) ^ 2 = 0 := by
    have h1 := lor_comb_self (ortho_cx he) u
    rw [huv, lor_smul, lor_comm, lor_smul, lor_cx, hyy, hux] at h1
    have h2 : ((-x none ^ 2 + ∑ j, x (some j) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast
      simp only [mul_pow, Complex.I_sq, ← mul_sum] at h1
      simp only [Complex.ofReal_zero, mul_zero] at h1
      linear_combination h1
    exact_mod_cast h2
  have hx0 : 0 ≤ x none := by
    rcases hy0.eq_or_lt with h | h
    · have h1 : y = 0 := by
        simp only [lor, ← h, ← _root_.pow_two] at hyy
        have h2 := (sum_eq_zero_iff_of_nonneg fun (i : Fin (m + 1)) _ => sq_nonneg (y i.succ)).1 (by simpa using hyy)
        funext p
        exact Fin.cases h.symm (fun i => pow_eq_zero_iff two_ne_zero |>.1 (h2 i (mem_univ _))) p
      simp [x, h1, lor]
    · have := lor_neg_of_cone h hyy.le he.2.2
      show 0 ≤ -lor y (e 0); linarith
  have h0' : eval u (pullB e G) = 0 := by rw [eval_pullB, huv]; exact h0
  have hd' : ∃ i, eval u (pderiv i (pullB e G)) ≠ 0 := by
    obtain ⟨w, hw, h1⟩ := hd
    by_contra hcon
    push Not at hcon
    apply h1
    show deriv _ _ = _
    rw [deriv_line, ← huv, ← comb_coords hσ he hw, ← D1_pullB, D1]
    exact sum_eq_zero fun i _ => by rw [hcon i, mul_zero]
  have key : eval u (pderiv none (pullB e G)) ≠ 0 ∧ D1 (pullB e G) u u = 0 ∧
      0 ≤ (eval u (box (pullB e G)) / eval u (pderiv none (pullB e G))).im := by
    rcases hx0.eq_or_lt with h | h
    · have hu0 : u = 0 := by
        rw [← h] at hxx
        have h2 := (sum_eq_zero_iff_of_nonneg fun (j : Fin m) _ => sq_nonneg (x (some j))).1 (by simpa using hxx)
        rw [hux]; funext a
        cases a with
        | none => simp [← h]
        | some j => simp [pow_eq_zero_iff two_ne_zero |>.1 (h2 j (mem_univ _))]
      rw [hu0] at h0' hd' ⊢
      obtain ⟨h1, h2⟩ := flat_vertex _ hz h0' hd'
      exact ⟨h1, by simp [D1], h2⟩
    · let n : Fin m → ℝ := fun j => x (some j) / x none
      have hn : ∑ j, n j ^ 2 = 1 := by
        simp only [n, div_pow, ← sum_div]
        rw [div_eq_one_iff_eq (by positivity)]; linarith
      have hun : u = ((x none : ℂ) * Complex.I) • nu n := by
        rw [hux]; funext a
        cases a with
        | none => simp [nu, mul_comm]
        | some j =>
          have : (x none : ℂ) ≠ 0 := by exact_mod_cast h.ne'
          simp only [nu, n, Pi.smul_apply, Option.elim, smul_eq_mul]; push_cast; field_simp
      rw [hun] at h0' hd' ⊢
      exact flat_null _ hz n hn _ h h0' hd'
  classical
  have e0 : ddir g v' (cx (e 0)) = eval u (pderiv none (pullB e G)) := by
    show deriv _ _ = _
    rw [deriv_line, ← huv, ← comb_none (e := e), ← D1_pullB, D1_single]
  have e1 : ddir g v' v' = D1 (pullB e G) u u := by
    show deriv _ _ = _
    rw [deriv_line, D1_pullB, huv]
  have e2 : wave e g v' = eval u (box (pullB e G)) := by rw [← wave_comb, huv]
  rw [e0, e1, e2]; exact key

end LeeYang
