import NoiseWindows.Coord
import NoiseWindows.Near

/-! # The generator on `r`, `1/r` and on the frequencies -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

section
variable (D : Par J) (S : St J)

lemma Xv_inl (i : Fin 2 ⊕ J) : Xv S (.inl i) = S (iX i) := by
  rcases i with i | i
  · revert i; rw [Fin.forall_fin_two]; simp [Xv, e_apply, iX]
  · simp [Xv, e_apply, iX]

lemma drift_iX (i : Fin 2 ⊕ J) : D.drift S (iX i)
    = rr S ^ D.l * Rf (S iy) * S (iX i) + D.om S * rotV S (iX i) := by
  have h := Xv_inl S i
  have h1 : (∑ j, ((D.bz j S).re • e (iz j 0) + (D.bz j S).im • e (iz j 1)) : St J) (iX i) = 0 := by
    simp [e_apply, iX]
  have h2 : ∀ k, (e (.inr k) : St J) (iX i) = 0 := fun k => by simp [e_apply, iX]
  simp only [iX] at *
  simp only [Par.drift, PiLp.add_apply, PiLp.smul_apply, h, h1, iZ, iu, iy, h2, smul_eq_mul]
  ring

lemma rotV_a0 : rotV S (iX (.inl 0)) = -(S (iA 1)) / 2 := by simp [rotV, e_apply, iX]
lemma rotV_a1 : rotV S (iX (.inl 1)) = S (iA 0) / 2 := by simp [rotV, e_apply, iX]
lemma rotV_x (j : J) : rotV S (iX (.inr j)) = 0 := by simp [rotV, e_apply, iX]

lemma pd_sq (i k : Idx J) : pd k (fun S : St J => S i ^ 2) S = if i = k then 2 * S i else 0 := by
  have h : fderiv ℝ (fun S : St J => S i ^ 2) S = (2 * S i) • pr i := by
    have := ((pr (J := J) i).hasFDerivAt (x := S)).pow 2
    simpa using this.fderiv
  rw [pd, h]; simp [e_apply]

end

omit [DecidableEq J] in
lemma rr_eq_sum : (rr (J := J)) = fun S => 1 + ∑ i : Fin 2 ⊕ J, S (iX i) ^ 2 := by
  funext S; rw [sum_sq_X]; ring

/-- `L r = 2 r^l R (r-1) + s (k+2)`. -/
lemma gen_rr (D : Par J) (s : ℝ) (S : St J) : gen D.drift s rr S
    = 2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1) + s * (2 + Fintype.card J) := by
  have hc : ∀ i : Fin 2 ⊕ J, ContDiff ℝ 2 fun S : St J => S (iX i) ^ 2 := fun i =>
    (contDiff_coord _).pow 2
  have h : gen D.drift s rr S = ∑ i : Fin 2 ⊕ J, (2 * S (iX i) * D.drift S (iX i) + s) := by
    rw [rr_eq_sum, gen_add contDiff_const (ContDiff.sum fun i _ => hc i), gen_const, zero_add,
      gen_sum Finset.univ hc]
    exact Finset.sum_congr rfl fun i _ => gen_sq _ _ _ _
  have h2 : ∑ i : Fin 2 ⊕ J, S (iX i) * rotV S (iX i) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, rotV_a0, rotV_a1]
    simp only [rotV_x, mul_zero, Finset.sum_const_zero]
    simp only [iX, iA]; ring
  have h3 : ∀ i : Fin 2 ⊕ J, 2 * S (iX i) * D.drift S (iX i) + s
      = 2 * (rr S ^ D.l * Rf (S iy)) * S (iX i) ^ 2 + 2 * D.om S * (S (iX i) * rotV S (iX i)) + s := by
    intro i; rw [drift_iX]; ring
  rw [h, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h2, sum_sq_X]
  simp; ring

lemma sum_pd_rr (S : St J) : ∑ i, pd i rr S ^ 2 = 4 * (rr S - 1) := by
  have h : ∀ k, pd k rr S = ∑ i : Fin 2 ⊕ J, if iX i = k then 2 * S (iX i) else 0 := by
    intro k
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin 2 ⊕ J)),
        DifferentiableAt ℝ (fun S : St J => S (iX i) ^ 2) S :=
      fun i _ => (diff_of ((contDiff_coord (iX i)).pow 2)) S
    rw [rr_eq_sum, pd, fderiv_const_add, fderiv_fun_sum hd, sum_apply]
    exact Finset.sum_congr rfl fun i _ => pd_sq S (iX i) k
  have hl : ∀ i : Fin 2 ⊕ J, pd (.inl i) rr S = 2 * S (iX i) := by
    intro i; rw [h]; simp [iX]
  have hr : ∀ i, pd (.inr i) rr S = 0 := fun i => by rw [h]; simp [iX]
  rw [Fintype.sum_sum_type]
  simp only [hl, hr]
  have := sum_sq_X S
  simp only [mul_pow, ← Finset.mul_sum]; rw [this]
  rw [show ∑ i : (J × Fin 2) ⊕ Fin 3, (0 : ℝ) ^ 2 = 0 by simp]; ring

omit [DecidableEq J] in
lemma fderiv_inv_fun {F : St J → ℝ} {S : St J} (hF : DifferentiableAt ℝ F S) (h0 : F S ≠ 0) :
    fderiv ℝ (fun S => (F S)⁻¹) S = -(F S ^ 2)⁻¹ • fderiv ℝ F S :=
  ((hasDerivAt_inv h0).comp_hasFDerivAt S hF.hasFDerivAt).fderiv

/-- `L (1/F) = - L F / F² + s |∇F|² / F³`. -/
lemma gen_inv {b : St J → St J} {s : ℝ} {F : St J → ℝ} (hF : ContDiff ℝ 2 F) (h1 : ∀ S, 1 ≤ F S)
    (S : St J) : gen b s (fun S => (F S)⁻¹) S
      = -(gen b s F S) * (F S)⁻¹ ^ 2 + s * (∑ i, pd i F S ^ 2) * (F S)⁻¹ ^ 3 := by
  have h0 : ∀ S, F S ≠ 0 := fun S => by linarith [h1 S]
  have hi : ContDiff ℝ 2 fun S => (F S)⁻¹ := hF.inv h0
  have hp : ∀ i, pd i (fun S => (F S)⁻¹) S = -(F S)⁻¹ ^ 2 * pd i F S := by
    intro i
    rw [pd, fderiv_inv_fun (diff_of hF S) (h0 S)]; simp [pd]
  have h := gen_mul (b := b) (s := s) hF hi S
  have e : (fun S => F S * (F S)⁻¹) = fun _ => (1 : ℝ) := funext fun S => mul_inv_cancel₀ (h0 S)
  have e2 : ∑ i, pd i F S * pd i (fun S => (F S)⁻¹) S = -(F S)⁻¹ ^ 2 * ∑ i, pd i F S ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hp]; ring
  rw [e, gen_const, e2] at h
  have h2 : F S * (F S)⁻¹ = 1 := mul_inv_cancel₀ (h0 S)
  linear_combination (F S)⁻¹ * (-h) - gen b s (fun S => (F S)⁻¹) S * h2

/-- `L (1/r)`. -/
lemma gen_rinv (D : Par J) (s : ℝ) (S : St J) : gen D.drift s (fun S => (rr S)⁻¹) S
    = -(2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1) + s * (2 + Fintype.card J)) * (rr S)⁻¹ ^ 2
      + 4 * s * (rr S - 1) * (rr S)⁻¹ ^ 3 := by
  rw [gen_inv PB_rr.1 one_le_rr, gen_rr, sum_pd_rr]; ring

omit [DecidableEq J] in
lemma gg_eq : (gg (J := J)) = fun S => 1 + (S (iA 0) ^ 2 + S (iA 1) ^ 2) := by
  funext S; unfold gg; ring

lemma pd_gg (i) (S : St J) : pd i gg S
    = (if iA 0 = i then 2 * S (iA 0) else 0) + (if iA 1 = i then 2 * S (iA 1) else 0) := by
  have h0 := (diff_of ((contDiff_coord (J := J) (iA 0)).pow 2)) S
  have h1 := (diff_of ((contDiff_coord (J := J) (iA 1)).pow 2)) S
  rw [gg_eq, pd, fderiv_const_add, fderiv_fun_add h0 h1, add_apply]
  exact congrArg₂ _ (pd_sq S _ _) (pd_sq S _ _)

lemma sum_pd_gg (S : St J) : ∑ i, pd i gg S ^ 2 = 4 * (gg S - 1) := by
  have hl : ∀ j : J, pd (ix j) gg S = 0 := fun j => by rw [pd_gg]; simp
  have hr : ∀ i, pd (.inr i) gg S = 0 := fun i => by rw [pd_gg]; simp
  have h0 : pd (iA 0) gg S = 2 * S (iA 0) := by rw [pd_gg]; simp
  have h1 : pd (iA 1) gg S = 2 * S (iA 1) := by rw [pd_gg]; simp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hl' : ∀ j : J, pd (Sum.inl (Sum.inr j)) gg S = 0 := hl
  have h0' : pd (Sum.inl (Sum.inl 0)) gg S = 2 * S (iA 0) := h0
  have h1' : pd (Sum.inl (Sum.inl 1)) gg S = 2 * S (iA 1) := h1
  simp only [hl', hr, h0', h1']
  simp only [gg]; simp; ring

/-- `L g = 2 r^l R (g-1) + 2 s`. -/
lemma gen_gg (D : Par J) (s : ℝ) (S : St J) : gen D.drift s gg S
    = 2 * (rr S ^ D.l * Rf (S iy)) * (gg S - 1) + 2 * s := by
  have h0 := (contDiff_coord (J := J) (iA 0)).pow 2
  have h1 := (contDiff_coord (J := J) (iA 1)).pow 2
  rw [gg_eq, gen_add contDiff_const (h0.add h1), gen_const, gen_add h0 h1, gen_sq, gen_sq]
  have a0 := drift_iX D S (.inl 0)
  have a1 := drift_iX D S (.inl 1)
  rw [rotV_a0] at a0; rw [rotV_a1] at a1
  simp only [iX] at a0 a1
  simp only [iA] at *
  rw [a0, a1]; ring

/-- `L λ = 2 r^l R λ/g + s (-2λ/g + 4λ(g-1)/g² + 1/g)`. -/
lemma gen_lam (D : Par J) (s : ℝ) (j : J) (S : St J) : gen D.drift s (lam j) S
    = (2 * (rr S ^ D.l * Rf (S iy)) * lam j S
      + s * (1 - 2 * lam j S + 4 * lam j S * (1 - (gg S)⁻¹))) * (gg S)⁻¹ := by
  have hx := (contDiff_coord (J := J) (ix j)).pow 2
  have hcross : ∑ i, pd i (fun S : St J => S (ix j) ^ 2) S * pd i (fun S : St J => (gg S)⁻¹) S = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pd_sq]
    split_ifs with h
    · have : pd i (fun S : St J => (gg S)⁻¹) S = 0 := by
        have e := fderiv_inv_fun (diff_of PB_gg.1 S) (gg_pos S).ne'
        have : pd i gg S = 0 := by rw [pd_gg, ← h]; simp
        rw [pd] at this
        rw [pd, e, smul_apply, this, smul_zero]
      rw [this, mul_zero]
    · rw [zero_mul]
  have e : lam (J := J) j = fun S => S (ix j) ^ 2 * (gg S)⁻¹ := rfl
  have a := drift_iX D S (.inr j)
  rw [rotV_x] at a; simp only [iX] at a
  have hg : gg S * (gg S)⁻¹ = 1 := mul_inv_cancel₀ (gg_pos S).ne'
  rw [e, gen_mul hx PB_ginv.1, hcross, gen_sq, gen_inv PB_gg.1 one_le_gg, gen_gg, sum_pd_gg]
  simp only [ix] at *
  rw [a]
  set R := rr S ^ D.l * Rf (S iy)
  set x := S (Sum.inl (Sum.inr j))
  set G := (gg S)⁻¹
  linear_combination (-2 * R * x ^ 2 * G + 4 * s * x ^ 2 * G ^ 2) * hg

/-- `|∇λ|² ≤ 8 (λ + λ²)/g`. -/
lemma sum_pd_lam_le (j : J) (S : St J) :
    ∑ i, pd i (lam j) S ^ 2 ≤ 8 * (lam j S + lam j S ^ 2) * (gg S)⁻¹ := by
  have hx := (contDiff_coord (J := J) (ix j)).pow 2
  have hp : ∀ i, pd i (lam j) S = S (ix j) ^ 2 * (-(gg S)⁻¹ ^ 2 * pd i gg S)
      + (gg S)⁻¹ * pd i (fun S : St J => S (ix j) ^ 2) S := by
    intro i
    have e := fderiv_inv_fun (diff_of PB_gg.1 S) (gg_pos S).ne'
    have el : lam (J := J) j = fun S => S (ix j) ^ 2 * (gg S)⁻¹ := rfl
    rw [el, pd, fderiv_fun_mul (diff_of hx S) (diff_of PB_ginv.1 S), e]
    simp [pd]
  have h1 : ∀ i, pd i (lam j) S ^ 2 ≤ 2 * (S (ix j) ^ 2 * (gg S)⁻¹ ^ 2) ^ 2 * pd i gg S ^ 2
      + 2 * (gg S)⁻¹ ^ 2 * pd i (fun S : St J => S (ix j) ^ 2) S ^ 2 := by
    intro i; rw [hp]
    nlinarith [sq_nonneg (S (ix j) ^ 2 * (-(gg S)⁻¹ ^ 2 * pd i gg S)
      - (gg S)⁻¹ * pd i (fun S : St J => S (ix j) ^ 2) S)]
  have h2 : ∑ i, pd i (fun S : St J => S (ix j) ^ 2) S ^ 2 = 4 * S (ix j) ^ 2 := by
    have : ∀ i, pd i (fun S : St J => S (ix j) ^ 2) S ^ 2
        = if ix j = i then (2 * S (ix j)) ^ 2 else 0 := fun i => by
      rw [pd_sq]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq]; simp; ring
  have hg : gg S * (gg S)⁻¹ = 1 := mul_inv_cancel₀ (gg_pos S).ne'
  have g01 := ginv_mem S
  have e : lam j S = S (ix j) ^ 2 * (gg S)⁻¹ := rfl
  calc _ ≤ ∑ i, (2 * (S (ix j) ^ 2 * (gg S)⁻¹ ^ 2) ^ 2 * pd i gg S ^ 2
      + 2 * (gg S)⁻¹ ^ 2 * pd i (fun S : St J => S (ix j) ^ 2) S ^ 2) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * (S (ix j) ^ 2 * (gg S)⁻¹ ^ 2) ^ 2 * (4 * (gg S - 1))
        + 2 * (gg S)⁻¹ ^ 2 * (4 * S (ix j) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_pd_gg, h2]
    _ = 8 * (lam j S ^ 2 * (1 - (gg S)⁻¹) + lam j S) * (gg S)⁻¹ := by
        rw [e]; linear_combination (8 * S (ix j) ^ 4 * (gg S)⁻¹ ^ 3) * hg
    _ ≤ _ := by
        have : lam j S ^ 2 * (1 - (gg S)⁻¹) ≤ lam j S ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) g01.1.le

end NoiseWindows
