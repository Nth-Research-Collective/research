import NoiseWindows.Coord

/-! # The two power terms `t⁴`, `t = (y²-4)₊`, and `Z⁸` -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- For a function of one coordinate, `L h = h' b_i + (s/2) h''`. -/
lemma gen_one {g g1 g2 : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t, HasDerivAt g1 (g2 t) t) (b : St J → St J) (s : ℝ) (i : Idx J) (S : St J) :
    gen b s (fun S => g (S i)) S = g1 (S i) * b S i + s / 2 * g2 (S i) := by
  rw [gen_comp (contDiff_coord i) hg hg1, gen_coord]
  congr 2
  simp [pd_coord]

/-- **`Z⁸`.** -/
lemma gen_Z8 (D : Par J) {s : ℝ} (hs : 0 ≤ s) (S : St J) :
    gen D.drift s (fun S => S iZ ^ 8) S
      ≤ -(7 * D.Ga S) * (S iZ ^ 2) ^ 4 + (28 * s) ^ 4 * (rr S ^ D.N3)⁻¹ := by
  have hr := one_le_rr S
  have h := gen_one (J := J) (g := fun t => t ^ 8) (g1 := fun t => 8 * t ^ 7) (g2 := fun t => 56 * t ^ 6)
    (fun t => by simpa using hasDerivAt_pow 8 t)
    (fun t => by
      exact ((hasDerivAt_pow 7 t).const_mul 8).congr_deriv (by norm_num; ring)) D.drift s iZ S
  rw [h, drift_iZ]
  have hp : 1 ≤ rr S ^ D.N3 := one_le_pow₀ hr
  have hG : rr S ^ D.N3 ≤ D.Ga S := by
    unfold Par.Ga; have : (0:ℝ) ≤ D.N2 := Nat.cast_nonneg _; nlinarith
  have hG1 : 0 < D.Ga S := by linarith
  have c := cube_absorb (a := 28 * s) (x := S iZ ^ 2) (by positivity) (sq_nonneg _) hG1
  have c2 : (28 * s) ^ 4 / D.Ga S ^ 3 ≤ (28 * s) ^ 4 * (rr S ^ D.N3)⁻¹ := by
    rw [div_eq_mul_inv]; gcongr
    exact hG.trans (le_self_pow₀ (by linarith) (by norm_num))
  nlinarith

/-- `((x² - 4)₊)⁴` and its derivatives. -/
def h4 (x : ℝ) : ℝ := max (x ^ 2 - 4) 0 ^ 4

lemma hasDerivAt_h4 (x : ℝ) : HasDerivAt h4 (8 * x * max (x ^ 2 - 4) 0 ^ 3) x := by
  have h := hasDerivAt_pos_part (h := fun t => t ^ 4) (h' := fun t => 4 * t ^ 3) (a := 4)
    (fun t _ => by simpa using hasDerivAt_pow 4 t) (by norm_num) (by norm_num) (x ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact (HasDerivAt.comp (h := fun x : ℝ => x ^ 2) x h h2).congr_deriv (by ring)

lemma hasDerivAt_h4' (x : ℝ) : HasDerivAt (fun x : ℝ => 8 * x * max (x ^ 2 - 4) 0 ^ 3)
    (8 * max (x ^ 2 - 4) 0 ^ 3 + 48 * x ^ 2 * max (x ^ 2 - 4) 0 ^ 2) x := by
  have h := hasDerivAt_pos_part (h := fun t => t ^ 3) (h' := fun t => 3 * t ^ 2) (a := 4)
    (fun t _ => by simpa using hasDerivAt_pow 3 t) (by norm_num) (by norm_num) (x ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => 8 * x) 8 x := by simpa using (hasDerivAt_id x).const_mul 8
  have h5 : HasDerivAt (fun x : ℝ => max (x ^ 2 - 4) 0 ^ 3) (3 * max (x ^ 2 - 4) 0 ^ 2 * (2 * x)) x :=
    HasDerivAt.comp (h := fun x : ℝ => x ^ 2) x h h2
  exact (h3.mul h5).congr_deriv (by ring)

lemma contDiff_h4 : ContDiff ℝ 2 h4 :=
  contDiff_two_of hasDerivAt_h4 hasDerivAt_h4' (by fun_prop)

omit [DecidableEq J] in
lemma ty4_eq : (fun S : St J => ty S ^ 4) = fun S => h4 (S iy) := rfl

/-- **`t⁴`.** -/
lemma gen_t4 (D : Par J) {s : ℝ} (hs : 0 ≤ s) (S : St J) :
    gen D.drift s (fun S => ty S ^ 4) S
      ≤ -(2 * D.Y S) * ty S ^ 4 + ((28 * s) ^ 4 + (96 * s) ^ 2) * (rr S ^ D.N4)⁻¹ := by
  have hr := one_le_rr S
  have hY : 1 ≤ D.Y S := one_le_pow₀ hr
  have hY0 : 0 < D.Y S := by linarith
  have ht := ty_nonneg S
  rw [ty4_eq, gen_one hasDerivAt_h4 hasDerivAt_h4', drift_iy, ← H0_mul_f]
  have et : max (S iy ^ 2 - 4) 0 = ty S := rfl
  rw [et]
  set y := S iy with hy
  set t := ty S with htdef
  have hf := f_mem D S
  have hH := one_le_H0 D S
  -- the drift term
  have k1 : 8 * y * t ^ 3 * (D.Y S * (D.H0 S * D.f S - D.H0 S * y)) ≤ -(4 * D.Y S) * t ^ 4 := by
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have hy2 : y ^ 2 = t + 4 := by
        have : t = max (y ^ 2 - 4) 0 := rfl
        rcases max_cases (y ^ 2 - 4) 0 with h | h
        · linarith [h.1]
        · linarith [h.1]
      have hya : 2 ≤ |y| := by
        by_contra hc; push_neg at hc
        have : y ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
        linarith
      have hyf : y * D.f S ≤ y ^ 2 / 2 := by
        calc y * D.f S ≤ |y| * 1 := by
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_of_nonneg hf.1]; gcongr; exact hf.2
          _ ≤ |y| * (|y| / 2) := by gcongr; linarith
          _ = y ^ 2 / 2 := by rw [← sq_abs y]; ring
      have hq : t / 2 ≤ y ^ 2 - y * D.f S := by linarith
      have hP : t / 2 ≤ D.H0 S * (y ^ 2 - y * D.f S) := by
        calc t / 2 ≤ 1 * (y ^ 2 - y * D.f S) := by linarith
          _ ≤ _ := by gcongr; linarith
      have : 0 ≤ 8 * t ^ 3 * D.Y S := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hP this]
  have k2 : s / 2 * (8 * t ^ 3 + 48 * y ^ 2 * t ^ 2) ≤ 28 * s * t ^ 3 + 96 * s * t ^ 2 := by
    have hy2 : y ^ 2 * t ^ 2 ≤ (t + 4) * t ^ 2 := by
      have : y ^ 2 - 4 ≤ t := le_max_left _ _
      gcongr; linarith
    nlinarith
  have c1 := cube_absorb (a := 28 * s) (x := t) (by positivity) ht hY0
  have c2 := sq_absorb (a := 96 * s) (x := t) hY0
  have d1 : (28 * s) ^ 4 / D.Y S ^ 3 ≤ (28 * s) ^ 4 * (D.Y S)⁻¹ := by
    rw [div_eq_mul_inv]; gcongr; exact le_self_pow₀ hY (by norm_num)
  have d2 : (96 * s) ^ 2 / D.Y S = (96 * s) ^ 2 * (D.Y S)⁻¹ := div_eq_mul_inv _ _
  have eY : (rr S ^ D.N4)⁻¹ = (D.Y S)⁻¹ := rfl
  rw [eY]
  linarith

end NoiseWindows
