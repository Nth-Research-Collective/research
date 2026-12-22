import Challenge

namespace Solution

open Matrix Challenge

section Riccati

/-- A function with `b' ≤ -b²` on `(0,∞)` is nonnegative. -/
lemma riccati_nonneg {b b' : ℝ → ℝ} (hd : ∀ s, 0 < s → HasDerivAt b (b' s) s)
    (hb : ∀ s, 0 < s → b' s ≤ -(b s) ^ 2) {s : ℝ} (hs : 0 < s) : 0 ≤ b s := by
  by_contra hneg
  push Not at hneg
  have anti : AntitoneOn b (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (hd u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      rw [(hd u hu).deriv]
      nlinarith [hb u hu, sq_nonneg (b u)]
  have neg : ∀ u, s ≤ u → b u < 0 := fun u hu =>
    lt_of_le_of_lt (anti hs (lt_of_lt_of_le hs hu) hu) hneg
  -- `1/b - u` is monotone on `[s,∞)`
  have mono : MonotoneOn (fun u => (b u)⁻¹ - u) (Set.Ici s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s)
    · intro u hu
      have h0 : 0 < u := lt_of_lt_of_le hs hu
      exact (((hd u h0).inv (neg u hu).ne).sub (hasDerivAt_id u)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have h0 : 0 < u := lt_trans hs hu
      exact (((hd u h0).inv (neg u hu.le).ne).sub
        (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have h0 : 0 < u := lt_trans hs hu
      have hne := (neg u (le_of_lt hu)).ne
      have hder := ((hd u h0).inv hne).sub (hasDerivAt_id u)
      have : deriv (fun u => (b u)⁻¹ - u) u = -b' u / b u ^ 2 - 1 := hder.deriv
      rw [this, sub_nonneg, le_div_iff₀ (by positivity)]
      linarith [hb u h0]
  set T := s - (b s)⁻¹ with hT
  have hinv : (b s)⁻¹ < 0 := inv_lt_zero.mpr hneg
  have hle : s ≤ T := by linarith
  have h1 := mono (Set.self_mem_Ici) hle hle
  have h2 : (b T)⁻¹ < 0 := inv_lt_zero.mpr (neg T hle)
  simp only at h1
  linarith

/-- A function with `b' ≤ -b²` on `(0,∞)` satisfies `s b(s) ≤ 1`. -/
lemma riccati_le {b b' : ℝ → ℝ} (hd : ∀ s, 0 < s → HasDerivAt b (b' s) s)
    (hb : ∀ s, 0 < s → b' s ≤ -(b s) ^ 2) {s : ℝ} (hs : 0 < s) : s * b s ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hbs : 0 < b s := by
    by_contra h
    push Not at h
    nlinarith
  have anti : AntitoneOn b (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (hd u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      rw [(hd u hu).deriv]
      nlinarith [hb u hu, sq_nonneg (b u)]
  have pos : ∀ u, 0 < u → u ≤ s → 0 < b u := fun u h0 hu =>
    lt_of_lt_of_le hbs (anti h0 hs hu)
  have hinv : (b s)⁻¹ < s := by
    rw [inv_lt_iff_one_lt_mul₀ hbs]
    linarith
  set e := (s - (b s)⁻¹) / 2 with he
  have he0 : 0 < e := by linarith
  have hes : e ≤ s := by
    have := inv_pos.mpr hbs
    linarith
  have mono : MonotoneOn (fun u => (b u)⁻¹ - u) (Set.Icc e s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc e s)
    · intro u hu
      have h0 : 0 < u := lt_of_lt_of_le he0 hu.1
      exact (((hd u h0).inv (pos u h0 hu.2).ne').sub
        (hasDerivAt_id u)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have h0 : 0 < u := lt_trans he0 hu.1
      exact (((hd u h0).inv (pos u h0 hu.2.le).ne').sub
        (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have h0 : 0 < u := lt_trans he0 hu.1
      have hne := (pos u h0 hu.2.le).ne'
      have hder := ((hd u h0).inv hne).sub (hasDerivAt_id u)
      have : deriv (fun u => (b u)⁻¹ - u) u = -b' u / b u ^ 2 - 1 := hder.deriv
      rw [this, sub_nonneg, le_div_iff₀ (by positivity)]
      linarith [hb u h0]
  have h1 := mono (Set.left_mem_Icc.mpr hes) (Set.right_mem_Icc.mpr hes) hes
  have h2 : 0 < (b e)⁻¹ := inv_pos.mpr (pos e he0 hes)
  simp only at h1
  linarith

end Riccati

section Beam

variable {R A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

lemma d1 (h : IsBeam R A A') {s : ℝ} (hs : 0 < s) (i j : Fin 2) :
    HasDerivAt (fun u => A u i j) (A' s i j) s :=
  (h.deriv_A s hs.le i j).hasDerivAt (Ici_mem_nhds hs)

lemma d2 (h : IsBeam R A A') {s : ℝ} (hs : 0 < s) (i j : Fin 2) :
    HasDerivAt (fun u => A' u i j) (-(R s i 0 * A s 0 j + R s i 1 * A s 1 j)) s := by
  have := (h.deriv_A' s hs.le i j).hasDerivAt (Ici_mem_nhds hs)
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using this

lemma symm01 (h : IsBeam R A A') {s : ℝ} (hs : 0 ≤ s) : R s 1 0 = R s 0 1 := by
  have := congrFun (congrFun (h.symm s hs) 0) 1
  simpa [Matrix.transpose_apply] using this

/-- The Wronskian of the two columns. -/
def wr (A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : ℝ :=
  A s 0 0 * A' s 0 1 + A s 1 0 * A' s 1 1 - A s 0 1 * A' s 0 0 - A s 1 1 * A' s 1 0

lemma wr_deriv (h : IsBeam R A A') {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (wr A A') 0 (Set.Ici 0) s := by
  have e := fun i j => h.deriv_A s hs i j
  have e' : ∀ i j, HasDerivWithinAt (fun u => A' u i j)
      (-(R s i 0 * A s 0 j + R s i 1 * A s 1 j)) (Set.Ici 0) s := by
    intro i j
    have := h.deriv_A' s hs i j
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have key := ((((e 0 0).mul (e' 0 1)).add ((e 1 0).mul (e' 1 1))).sub
    ((e 0 1).mul (e' 0 0))).sub ((e 1 1).mul (e' 1 0))
  have hs' := symm01 h hs
  refine (key.congr_deriv ?_).congr_of_mem (fun u _ => ?_) hs
  · rw [hs']; ring
  · simp [wr]

lemma wr_zero (h : IsBeam R A A') {s : ℝ} (hs : 0 ≤ s) : wr A A' s = 0 := by
  have h0 : wr A A' 0 = 0 := by simp [wr, h.vertex]
  have := constant_of_has_deriv_right_zero (f := wr A A') (a := 0) (b := s)
    (fun u hu => ((wr_deriv h hu.1).mono Set.Icc_subset_Ici_self).continuousWithinAt)
    (fun u hu => (wr_deriv h hu.1).mono (Set.Ici_subset_Ici.mpr hu.1)) s
    (Set.right_mem_Icc.mpr hs)
  rw [this, h0]

/-- Determinant. -/
def D (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : ℝ := A s 0 0 * A s 1 1 - A s 0 1 * A s 1 0

lemma D_ne (h : IsBeam R A A') {s : ℝ} (hs : 0 < s) : D A s ≠ 0 := by
  have := h.noConj s hs
  rwa [Matrix.det_fin_two] at this

/-- Entries of `A' A⁻¹`: half trace, half difference, off-diagonal. -/
noncomputable def b (A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : ℝ :=
  (A' s 0 0 * A s 1 1 + A s 0 0 * A' s 1 1 - A' s 0 1 * A s 1 0 - A s 0 1 * A' s 1 0) / (2 * D A s)

noncomputable def U (A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : ℝ :=
  (A' s 0 0 * A s 1 1 - A' s 0 1 * A s 1 0 + A' s 1 0 * A s 0 1 - A' s 1 1 * A s 0 0) / (2 * D A s)

noncomputable def V (A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : ℝ :=
  (A' s 0 1 * A s 0 0 - A' s 0 0 * A s 0 1) / D A s

/-- Raychaudhuri equation. -/
lemma ray (h : IsBeam R A A') {s : ℝ} (hs : 0 < s) :
    HasDerivAt (b A A') (-(b A A' s) ^ 2 - (U A A' s ^ 2 + V A A' s ^ 2)
      - (R s 0 0 + R s 1 1) / 2) s := by
  have e := fun i j => d1 h hs i j
  have e' := fun i j => d2 h hs i j
  have hD := D_ne h hs
  have dD : HasDerivAt (D A) (A' s 0 0 * A s 1 1 + A s 0 0 * A' s 1 1
      - (A' s 0 1 * A s 1 0 + A s 0 1 * A' s 1 0)) s :=
    ((e 0 0).mul (e 1 1)).sub ((e 0 1).mul (e 1 0))
  have dN := ((((e' 0 0).mul (e 1 1)).add ((e 0 0).mul (e' 1 1))).sub
    ((e' 0 1).mul (e 1 0))).sub ((e 0 1).mul (e' 1 0))
  have key := dN.div (dD.const_mul 2) (mul_ne_zero two_ne_zero hD)
  have hw := wr_zero h hs.le
  have hs' := symm01 h hs.le
  refine (key.congr_deriv ?_)
  simp only [b, U, V, wr, Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at hw ⊢
  rw [hs']
  field_simp
  simp only [D] at hD ⊢
  linear_combination (4 * (A' s 0 1 * A s 0 0 - A' s 0 0 * A s 0 1)) * hw

lemma trace_nonneg (h : IsBeam R A A') {s : ℝ} (hs : 0 < s) : 0 ≤ R s 0 0 + R s 1 1 := by
  have := h.nec s hs.le
  rwa [Matrix.trace_fin_two] at this

lemma b_nonneg (h : IsBeam R A A') {s : ℝ} (hs : 0 < s) : 0 ≤ b A A' s :=
  riccati_nonneg (fun _ hu => ray h hu)
    (fun u hu => by nlinarith [trace_nonneg h hu, sq_nonneg (U A A' u), sq_nonneg (V A A' u)]) hs

lemma b_le (h : IsBeam R A A') {s : ℝ} (hs : 0 < s) : s * b A A' s ≤ 1 :=
  riccati_le (fun _ hu => ray h hu)
    (fun u hu => by nlinarith [trace_nonneg h hu, sq_nonneg (U A A' u), sq_nonneg (V A A' u)]) hs

/-- Components of `A(s)a`. -/
def y (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) : ℝ :=
  A s i 0 * a 0 + A s i 1 * a 1

def X (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  y A a 0 s ^ 2 + y A a 1 s ^ 2

lemma X_pos (h : IsBeam R A A') {a : Fin 2 → ℝ} (ha : a ≠ 0) {s : ℝ} (hs : 0 < s) :
    0 < X A a s := by
  have hD := D_ne h hs
  by_contra hn
  push Not at hn
  have h0 : y A a 0 s = 0 := by
    have : y A a 0 s ^ 2 = 0 := by
      unfold X at hn; nlinarith [sq_nonneg (y A a 0 s), sq_nonneg (y A a 1 s)]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have h1 : y A a 1 s = 0 := by
    have : y A a 1 s ^ 2 = 0 := by
      unfold X at hn; nlinarith [sq_nonneg (y A a 0 s), sq_nonneg (y A a 1 s)]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  unfold y at h0 h1
  have a0 : D A s * a 0 = 0 := by unfold D; linear_combination A s 1 1 * h0 - A s 0 1 * h1
  have a1 : D A s * a 1 = 0 := by unfold D; linear_combination A s 0 0 * h1 - A s 1 0 * h0
  apply ha
  ext i
  fin_cases i
  · simpa [hD] using a0
  · simpa [hD] using a1

lemma X_deriv (h : IsBeam R A A') (a : Fin 2 → ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (X A a) (2 * (b A A' s * X A a s + U A A' s * (y A a 0 s ^ 2 - y A a 1 s ^ 2)
      + 2 * V A A' s * (y A a 0 s * y A a 1 s))) s := by
  have e := fun i j => d1 h hs i j
  have dy : ∀ i, HasDerivAt (y A a i) (A' s i 0 * a 0 + A' s i 1 * a 1) s :=
    fun i => ((e i 0).mul_const (a 0)).add ((e i 1).mul_const (a 1))
  have key := ((dy 0).pow 2).add ((dy 1).pow 2)
  have hD := D_ne h hs
  have hw := wr_zero h hs.le
  refine key.congr_deriv ?_
  simp only [wr] at hw
  simp only [b, U, V, X]
  field_simp
  simp only [y, D, Nat.cast_ofNat]
  linear_combination (-2 * (A s 0 0 * a 0 + A s 0 1 * a 1) * (A s 1 0 * a 0 + A s 1 1 * a 1)) * hw

lemma c_pos : 1 < c := by
  have : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold c; linarith

/-- The pointwise bound: with `β = s b`, `T = s²(U²+V²)`,
`s⟨x,Bx⟩ ≤ (β + √2 T + √2/8)|x|²`. -/
lemma quad_bound (s u v y0 y1 : ℝ) :
    s * (u * (y0 ^ 2 - y1 ^ 2) + 2 * v * (y0 * y1)) ≤
      (Real.sqrt 2 * (s ^ 2 * (u ^ 2 + v ^ 2)) + Real.sqrt 2 / 8) * (y0 ^ 2 + y1 ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  set T := s ^ 2 * (u ^ 2 + v ^ 2) with hT
  have e1 : (s * (u * (y0 ^ 2 - y1 ^ 2) + 2 * v * (y0 * y1))) ^ 2 ≤ T * (y0 ^ 2 + y1 ^ 2) ^ 2 := by
    have : T * (y0 ^ 2 + y1 ^ 2) ^ 2 - (s * (u * (y0 ^ 2 - y1 ^ 2) + 2 * v * (y0 * y1))) ^ 2
        = s ^ 2 * (v * (y0 ^ 2 - y1 ^ 2) - 2 * u * (y0 * y1)) ^ 2 := by rw [hT]; ring
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (v * (y0 ^ 2 - y1 ^ 2) - 2 * u * (y0 * y1)))]
  have e2 : T ≤ (Real.sqrt 2 * T + Real.sqrt 2 / 8) ^ 2 := by
    have : (Real.sqrt 2 * T + Real.sqrt 2 / 8) ^ 2 = Real.sqrt 2 ^ 2 * (T + 1 / 8) ^ 2 := by ring
    rw [this, h2]
    nlinarith [sq_nonneg (T - 1 / 8)]
  calc _ ≤ T * (y0 ^ 2 + y1 ^ 2) ^ 2 := e1
    _ ≤ (Real.sqrt 2 * T + Real.sqrt 2 / 8) ^ 2 * (y0 ^ 2 + y1 ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

lemma log_growth (h : IsBeam R A A') {a : Fin 2 → ℝ} (ha : a ≠ 0) {s₁ s₂ : ℝ} (h1 : 0 < s₁)
    (h12 : s₁ ≤ s₂) : Real.log (X A a s₂) ≤
      Real.log (X A a s₁) + 2 * c * (Real.log s₂ - Real.log s₁) + 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  let Psi : ℝ → ℝ := fun s =>
    Real.log (X A a s) - 2 * c * Real.log s + 2 * Real.sqrt 2 * (s * b A A' s)
  have hder : ∀ s, 0 < s → HasDerivAt Psi
      (2 * (b A A' s * X A a s + U A A' s * (y A a 0 s ^ 2 - y A a 1 s ^ 2)
        + 2 * V A A' s * (y A a 0 s * y A a 1 s)) / X A a s - 2 * c * s⁻¹
        + 2 * Real.sqrt 2 * (1 * b A A' s + s * (-(b A A' s) ^ 2 - (U A A' s ^ 2 + V A A' s ^ 2)
      - (R s 0 0 + R s 1 1) / 2))) s := by
    intro s hs
    exact (((X_deriv h a hs).log (X_pos h ha hs).ne').sub
      ((Real.hasDerivAt_log hs.ne').const_mul (2 * c))).add
      (((hasDerivAt_id s).mul (ray h hs)).const_mul (2 * Real.sqrt 2))
  have anti : AntitoneOn Psi (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun u hu => (hder u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      exact (hder u hu).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      have hs0 : 0 < s := hs
      rw [(hder s hs).deriv]
      have hX := X_pos h ha hs0
      have hq := quad_bound s (U A A' s) (V A A' s) (y A a 0 s) (y A a 1 s)
      have hXe : y A a 0 s ^ 2 + y A a 1 s ^ 2 = X A a s := rfl
      rw [hXe] at hq
      have htr := trace_nonneg h hs0
      set β := b A A' s
      set T := U A A' s ^ 2 + V A A' s ^ 2
      have hq' : (U A A' s * (y A a 0 s ^ 2 - y A a 1 s ^ 2)
          + 2 * V A A' s * (y A a 0 s * y A a 1 s)) / X A a s ≤
          (Real.sqrt 2 * (s ^ 2 * T) + Real.sqrt 2 / 8) / s := by
        rw [div_le_div_iff₀ hX hs0]; linarith
      have split : 2 * (β * X A a s + U A A' s * (y A a 0 s ^ 2 - y A a 1 s ^ 2)
          + 2 * V A A' s * (y A a 0 s * y A a 1 s)) / X A a s
          = 2 * β + 2 * ((U A A' s * (y A a 0 s ^ 2 - y A a 1 s ^ 2)
          + 2 * V A A' s * (y A a 0 s * y A a 1 s)) / X A a s) := by
        field_simp; ring
      rw [split]
      have hfin : 2 * β + 2 * ((Real.sqrt 2 * (s ^ 2 * T) + Real.sqrt 2 / 8) / s) - 2 * c * s⁻¹
          + 2 * Real.sqrt 2 * (1 * β + s * (-β ^ 2 - T - (R s 0 0 + R s 1 1) / 2))
          = -(2 * Real.sqrt 2 * (s * β - c / Real.sqrt 2) ^ 2) / s
            - Real.sqrt 2 * s * (R s 0 0 + R s 1 1) := by
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        unfold c
        field_simp
        ring_nf
        simp only [h2]
        ring
      have hneg1 : -(2 * Real.sqrt 2 * (s * β - c / Real.sqrt 2) ^ 2) / s ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by
          have := mul_nonneg (mul_nonneg two_pos.le hp) (sq_nonneg (s * β - c / Real.sqrt 2))
          linarith) hs0.le
      have hneg2 : 0 ≤ Real.sqrt 2 * s * (R s 0 0 + R s 1 1) := by positivity
      linarith
  have hs2 : 0 < s₂ := lt_of_lt_of_le h1 h12
  have := anti (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr hs2) h12
  simp only [Psi] at this
  have b1 := b_le h h1
  have b2 := mul_nonneg hs2.le (b_nonneg h hs2)
  nlinarith [mul_le_mul_of_nonneg_left b1 hp, mul_nonneg hp b2]

lemma nrm_mulVec (a : Fin 2 → ℝ) (s : ℝ) : nrm (A s *ᵥ a) = Real.sqrt (X A a s) := by
  simp [nrm, X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem spreading_proof : Challenge.spreading := by
  intro R A A' h s₁ s₂ h1 h12 x
  have hs2 : 0 < s₂ := lt_of_lt_of_le h1 h12
  have hu : IsUnit (A s₁).det := (h.noConj s₁ h1).isUnit
  set a := (A s₁)⁻¹ *ᵥ x with ha
  have hx : A s₁ *ᵥ a = x := by
    rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hx2 : (A s₂ * (A s₁)⁻¹) *ᵥ x = A s₂ *ᵥ a := by rw [ha, Matrix.mulVec_mulVec]
  rw [hx2]
  have hnx : nrm x = nrm (A s₁ *ᵥ a) := by rw [hx]
  rw [hnx]
  by_cases h0 : a = 0
  · rw [h0]; simp [nrm]
  · rw [nrm_mulVec, nrm_mulVec]
    have X1 := X_pos h h0 h1
    have X2 := X_pos h h0 hs2
    have hr : 0 < s₂ / s₁ := div_pos hs2 h1
    have hrc : 0 < (s₂ / s₁) ^ c := Real.rpow_pos_of_pos hr c
    have hsq : 0 < Real.sqrt (X A a s₁) := Real.sqrt_pos.mpr X1
    rw [← Real.log_le_log_iff (Real.sqrt_pos.mpr X2) (by positivity),
      Real.log_mul (by positivity) hsq.ne', Real.log_mul (Real.exp_pos _).ne' hrc.ne',
      Real.log_exp, Real.log_rpow hr, Real.log_div hs2.ne' h1.ne', Real.log_sqrt X2.le,
      Real.log_sqrt X1.le]
    linarith [log_growth h h0 h1 h12]

end Beam

section Sharp

/-- First diagonal entry of the example, and its derivative. -/
noncomputable def f (s : ℝ) : ℝ := ((1 + s) ^ c - (1 + s) ^ (1 - c)) / (2 * c - 1)
noncomputable def f' (s : ℝ) : ℝ :=
  (c * (1 + s) ^ (c - 1) - (1 - c) * (1 + s) ^ (-c)) / (2 * c - 1)
/-- Second diagonal entry, and its derivative. -/
noncomputable def g (s : ℝ) : ℝ := (1 + s) ^ (1 / 2 : ℝ) * Real.log (1 + s)
noncomputable def g' (s : ℝ) : ℝ :=
  (1 + s) ^ (-(1 / 2) : ℝ) * (Real.log (1 + s) / 2 + 1)

lemma c_quad : c * (c - 1) = 1 / 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold c; linear_combination h2 / 4

lemma shift (s : ℝ) : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by
  simpa using (hasDerivAt_id s).const_add 1

lemma dpow (e : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun u : ℝ => (1 + u) ^ e) (e * (1 + s) ^ (e - 1)) s := by
  have := (shift s).rpow_const (p := e) (Or.inl (by positivity : (1 + s) ≠ 0))
  simpa using this

lemma f_deriv {s : ℝ} (hs : 0 ≤ s) : HasDerivAt f (f' s) s := by
  have := ((dpow c hs).sub (dpow (1 - c) hs)).div_const (2 * c - 1)
  refine this.congr_deriv ?_
  unfold f'
  rw [show 1 - c - 1 = -c by ring]

lemma f'_deriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt f' (1 / 4 * ((1 + s) ^ 2)⁻¹ * f s) s := by
  have hp : 0 < 1 + s := by positivity
  have := (((dpow (c - 1) hs).const_mul c).sub
    ((dpow (-c) hs).const_mul (1 - c))).div_const (2 * c - 1)
  refine this.congr_deriv ?_
  have e1 : (1 + s) ^ (c - 1 - 1) = (1 + s) ^ c * ((1 + s) ^ 2)⁻¹ := by
    rw [show c - 1 - 1 = c - (2 : ℕ) by push_cast; ring, Real.rpow_sub_natCast hp.ne',
      div_eq_mul_inv]
  have e2 : (1 + s) ^ (-c - 1) = (1 + s) ^ (1 - c) * ((1 + s) ^ 2)⁻¹ := by
    rw [show -c - 1 = 1 - c - (2 : ℕ) by push_cast; ring, Real.rpow_sub_natCast hp.ne',
      div_eq_mul_inv]
  rw [e1, e2]
  unfold f
  have := c_quad
  linear_combination ((1 + s) ^ c - (1 + s) ^ (1 - c)) * ((1 + s) ^ 2)⁻¹ / (2 * c - 1) * this

lemma g_deriv {s : ℝ} (hs : 0 ≤ s) : HasDerivAt g (g' s) s := by
  have hp : 0 < 1 + s := by positivity
  have := (dpow (1 / 2) hs).mul ((shift s).log hp.ne')
  refine this.congr_deriv ?_
  have e : (1 + s) ^ (1 / 2 : ℝ) = (1 + s) ^ (-(1 / 2) : ℝ) * (1 + s) := by
    rw [← Real.rpow_add_one hp.ne']; norm_num
  unfold g'
  rw [e, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
  field_simp

lemma g'_deriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt g' (-(1 / 4 * ((1 + s) ^ 2)⁻¹ * g s)) s := by
  have hp : 0 < 1 + s := by positivity
  have := (dpow (-(1 / 2)) hs).mul ((((shift s).log hp.ne').div_const 2).add_const 1)
  refine this.congr_deriv ?_
  have e : (1 + s) ^ (-(1 / 2) - 1 : ℝ) = (1 + s) ^ (1 / 2 : ℝ) * ((1 + s) ^ 2)⁻¹ := by
    rw [show (-(1 / 2) - 1 : ℝ) = 1 / 2 - (2 : ℕ) by push_cast; norm_num,
      Real.rpow_sub_natCast hp.ne', div_eq_mul_inv]
  have e' : (1 + s) ^ (-(1 / 2) : ℝ) = (1 + s) ^ (1 / 2 : ℝ) * (1 + s)⁻¹ := by
    rw [show (-(1 / 2) : ℝ) = 1 / 2 - (1 : ℕ) by push_cast; norm_num,
      Real.rpow_sub_natCast hp.ne', div_eq_mul_inv, pow_one]
  rw [e, e']
  unfold g
  field_simp
  ring

lemma f_pos {s : ℝ} (hs : 0 < s) : 0 < f s := by
  have := c_pos
  unfold f
  apply div_pos _ (by linarith)
  rw [sub_pos]
  exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)

lemma g_pos {s : ℝ} (hs : 0 < s) : 0 < g s := by
  have : 0 < Real.log (1 + s) := Real.log_pos (by linarith)
  unfold g; positivity

lemma f_growth {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) :
    (2 : ℝ) ^ (-c) * (s₂ / s₁) ^ c * f s₁ ≤ f s₂ := by
  have hc := c_pos
  have p1 : 0 < 1 + s₁ := by linarith
  have p2 : 0 < 1 + s₂ := by linarith
  have form : ∀ s : ℝ, 0 < 1 + s →
      f s = (1 + s) ^ c * ((1 - (1 + s) ^ (1 - 2 * c)) / (2 * c - 1)) := by
    intro s hs
    unfold f
    rw [show 1 - c = c + (1 - 2 * c) by ring, Real.rpow_add hs]
    ring
  have mono : (1 - (1 + s₁) ^ (1 - 2 * c)) / (2 * c - 1) ≤
      (1 - (1 + s₂) ^ (1 - 2 * c)) / (2 * c - 1) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    have := Real.rpow_le_rpow_of_nonpos p1 (by linarith : 1 + s₁ ≤ 1 + s₂)
      (by linarith : 1 - 2 * c ≤ 0)
    linarith
  have nn : 0 ≤ (1 - (1 + s₁) ^ (1 - 2 * c)) / (2 * c - 1) := by
    have := f_pos (by linarith : 0 < s₁)
    rw [form s₁ p1] at this
    exact ((mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos p1 c)).mp this).le
  have hs1 : 0 < s₁ := by linarith
  have hs2 : 0 < s₂ := by linarith
  have hr : 0 < s₂ / s₁ := div_pos hs2 hs1
  have ratio : (2 : ℝ) ^ (-c) * (s₂ / s₁) ^ c * (1 + s₁) ^ c ≤ (1 + s₂) ^ c := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      ← Real.mul_rpow (by norm_num) hr.le, ← Real.mul_rpow (by positivity) p1.le]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    have : 2⁻¹ * (s₂ / s₁) * (1 + s₁) = s₂ * (1 + s₁) / (2 * s₁) := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  rw [form s₁ p1, form s₂ p2]
  calc _ = ((2 : ℝ) ^ (-c) * (s₂ / s₁) ^ c * (1 + s₁) ^ c)
        * ((1 - (1 + s₁) ^ (1 - 2 * c)) / (2 * c - 1)) := by ring
    _ ≤ (1 + s₂) ^ c * ((1 - (1 + s₂) ^ (1 - 2 * c)) / (2 * c - 1)) := by
        apply mul_le_mul ratio mono nn (by positivity)

theorem sharp_proof : Challenge.sharp := by
  have hc := c_pos
  refine ⟨fun s => !![-(1 / 4 * ((1 + s) ^ 2)⁻¹), 0; 0, 1 / 4 * ((1 + s) ^ 2)⁻¹],
    fun s => !![f s, 0; 0, g s], fun s => !![f' s, 0; 0, g' s], ?_, ?_, ?_, ?_⟩
  · constructor
    · intro s hs i j
      fin_cases i <;> fin_cases j
      · simpa using (f_deriv hs).hasDerivWithinAt
      · simpa using hasDerivWithinAt_const s (Set.Ici 0) (0 : ℝ)
      · simpa using hasDerivWithinAt_const s (Set.Ici 0) (0 : ℝ)
      · simpa using (g_deriv hs).hasDerivWithinAt
    · intro s hs i j
      fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using (f'_deriv hs).hasDerivWithinAt
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          hasDerivWithinAt_const s (Set.Ici 0) (0 : ℝ)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          hasDerivWithinAt_const s (Set.Ici 0) (0 : ℝ)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using (g'_deriv hs).hasDerivWithinAt
    · intro s _
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro s _
      simp [Matrix.trace_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [f, g]
    · intro s hs
      rw [Matrix.det_fin_two]
      simpa using ⟨(f_pos hs).ne', (g_pos hs).ne'⟩
  · ext i j
    have : 2 * c - 1 ≠ 0 := by linarith
    fin_cases i <;> fin_cases j <;> simp [f', g']
    rw [div_eq_one_iff_eq this]; ring
  · intro s _
    simp [Matrix.trace_fin_two]
  · intro s₁ s₂ h1 h12
    have hs1 : 0 < s₁ := by linarith
    have hs2 : 0 < s₂ := by linarith
    have F1 := f_pos hs1
    have F2 := f_pos hs2
    have hdet : IsUnit (!![f s₁, 0; 0, g s₁] : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [Matrix.det_fin_two]
      simpa using ⟨F1.ne', (g_pos hs1).ne'⟩
    refine ⟨(!![f s₁, 0; 0, g s₁] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0], ?_, ?_⟩
    · simp [nrm, Real.sqrt_sq F1.le, F1]
    · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
      simpa [nrm, Real.sqrt_sq F1.le, Real.sqrt_sq F2.le] using f_growth h1 h12

end Sharp

theorem answer : Challenge.spreading ∧ Challenge.sharp := ⟨spreading_proof, sharp_proof⟩

end Solution
