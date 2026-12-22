import SoftHom

/-! Translation averages of the bond, and the cost of the flat flow. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ} {M : ℕ}

theorem K2_total (M : ℕ) : ∑ z, mat hard M M (K2 hard z z) = (M : ℂ) • 1 := by
  have h := Ym_eq (hard := hard) (M := M) fun _ => 1
  simp only [Ym, Complex.ofReal_one, one_smul, yv_one] at h
  rw [h]
  ext p q
  by_cases e : p = q <;> simp [Matrix.one_apply, Matrix.diagonal_apply, e]

/-! ### The bond is at most the number on its ends -/

theorem mat_low_zero {K : ℕ} (S : Op2 X) {T : Op2 X} (hT : Sh hard T 1 0) :
    mat hard K 0 (S * T) = 0 := by
  ext p q
  by_contra hne
  obtain ⟨r, _, h₂⟩ := exists_mid hne
  have h₃ := (hT r (occ q) (occ_good q) h₂).2
  rw [occ_num] at h₃
  omega

variable (hard) in
def dl (x y : X) : Op2 X := ten (low hard x) 1 - ten (low hard y) 1
variable (hard) in
def dr (x y : X) : Op2 X := ten 1 (low hard x) - ten 1 (low hard y)
variable (hard) in
def dl' (x y : X) : Op2 X := ten (rai hard x) 1 - ten (rai hard y) 1
variable (hard) in
def dr' (x y : X) : Op2 X := ten 1 (rai hard x) - ten 1 (rai hard y)

theorem dl_sh (x y : X) : Sh hard (dl hard x y) 1 0 :=
  ((Sh1.low x).ten Sh1.one).sub ((Sh1.low y).ten Sh1.one)
theorem dr_sh (x y : X) : Sh hard (dr hard x y) 1 0 :=
  (Sh1.one.ten (Sh1.low x)).sub (Sh1.one.ten (Sh1.low y))

theorem dl_adj (x y : X) : Adj (dl' hard x y) (dl hard x y) := fun p q => by
  rw [dl', dl, ent_sub, ent_sub, star_sub, ent_ten, ent_ten, ent_ten, ent_ten, star_mul', star_mul',
    ← star_rai, ← star_rai, ← star_one]
theorem dr_adj (x y : X) : Adj (dr' hard x y) (dr hard x y) := fun p q => by
  rw [dr', dr, ent_sub, ent_sub, star_sub, ent_ten, ent_ten, ent_ten, ent_ten, star_mul', star_mul',
    ← star_rai, ← star_rai, ← star_one]

theorem gap_eq (x y : X) : dl' hard x y * dl hard x y + dr' hard x y * dr hard x y =
    K2 hard x x + K2 hard y y - (K2 hard x y + K2 hard y x) := by
  rw [dl, dl', dr, dr', K2, K2, K2, K2]
  simp only [mul_sub, sub_mul, ten_mul, one_mul]
  abel

theorem bond_psd (h : Sys w U β) (x y : X) {Q : Mat₂ hard M} (hQ : Qᴴ = Q) :
    tr2 w U v β (Q * (mat hard M M (K2 hard x y) + mat hard M M (K2 hard y x)) * Q) ≤
      tr2 w U v β (Q * (mat hard M M (K2 hard x x) + mat hard M M (K2 hard y y)) * Q) := by
  have key : 0 ≤ tr2 w U v β (Q * mat hard M M (dl' hard x y * dl hard x y) * Q) +
      tr2 w U v β (Q * mat hard M M (dr' hard x y * dr hard x y) * Q) := by
    rcases M with - | M
    · rw [mat_low_zero _ (dl_sh x y), mat_low_zero _ (dr_sh x y)]
      simp [tr2]
    · have p {S T : Op2 X} (hT : Sh hard T 1 0) (ha : Adj S T) :
          0 ≤ tr2 w U v β (Q * mat hard (M + 1) (M + 1) (S * T) * Q) := by
        have hp := trace_exp_psd (A2_herm (hard := hard) (v := v) h (M + 1)) (mat hard M (M + 1) T * Q)
        rw [conjTranspose_mul, hQ, mat_star ha] at hp
        rw [← mat_mul S hT (M := M) (by omega)]
        refine hp.trans (le_of_eq ?_)
        rw [tr2, e2]
        simp only [Matrix.mul_assoc]
      exact add_nonneg (p (dl_sh x y) (dl_adj x y)) (p (dr_sh x y) (dr_adj x y))
  rw [← tr2_add, ← Matrix.add_mul, ← Matrix.mul_add, ← mat_add, gap_eq, mat_sub, mat_add, mat_add,
    Matrix.mul_sub, Matrix.sub_mul, tr2_sub] at key
  linarith

/-! ### Relabelling -/

theorem tr2_rel (σ : Equiv.Perm X) (hσ : ∀ x, hard (σ x) = hard x)
    (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x) (hv : ∀ x, v (σ x) = v x)
    (T : Mat₂ hard M) : tr2 w U v β (rel₂ σ hσ M T) = tr2 w U v β T := by
  rw [tr2, tr2]
  conv_lhs => rw [← rel₂_e2 σ hσ hw hU hv M, ← map_mul, trace_rel₂]

theorem rel₂_Bm (σ : Equiv.Perm X) (hσ : ∀ x, hard (σ x) = hard x) (c : X → ℝ) :
    rel₂ σ hσ M (Bm hard (fun u => c (σ u)) M) = Bm hard c M := by
  rw [Bm, map_sum]
  refine (Finset.sum_congr rfl fun u _ => ?_).trans
    (Equiv.sum_comp σ fun u => (c u : ℂ) • mat hard M M (E2 hard u u))
  rw [map_smul, rel₂_E2]

theorem rel₂_qf (σ : Equiv.Perm X) (hσ : ∀ x, hard (σ x) = hard x) (c d : X → ℝ) (T : Mat₂ hard M) :
    rel₂ σ hσ M (qf hard (fun u => c (σ u)) (fun u => d (σ u)) T) = qf hard c d (rel₂ σ hσ M T) := by
  unfold qf antiComm
  simp only [map_smul, map_add, map_mul, rel₂_Bm]

section Hom

variable [AddCommGroup X]

/-- A bond between symmetric operators, averaged over translations. -/
theorem bond_average (t : Hom hard w U v) (h : Sys w U β) (x y : X) {Q : Mat₂ hard M} (hQ : Qᴴ = Q)
    (hr : ∀ c, rel₂ (Equiv.addLeft c) (t.hard c) M Q = Q) :
    vol X * tr2 w U v β (Q * (mat hard M M (K2 hard x y) + mat hard M M (K2 hard y x)) * Q) ≤
      2 * M * tr2 w U v β (Q * Q) := by
  let f : X → ℝ := fun c => tr2 w U v β (Q * (mat hard M M (K2 hard (c + x) (c + y)) +
    mat hard M M (K2 hard (c + y) (c + x))) * Q)
  have h₁ (c : X) : f c = tr2 w U v β (Q * (mat hard M M (K2 hard x y) +
      mat hard M M (K2 hard y x)) * Q) := by
    have := tr2_rel (β := β) (Equiv.addLeft c) (t.hard c) (t.w c) (t.U c) (t.v c)
      (Q * (mat hard M M (K2 hard x y) + mat hard M M (K2 hard y x)) * Q)
    rw [map_mul, map_mul, map_add, hr, rel₂_K2, rel₂_K2] at this
    exact this
  have h₂ : ∑ c, f c = vol X * tr2 w U v β (Q * (mat hard M M (K2 hard x y) +
      mat hard M M (K2 hard y x)) * Q) := by
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [← h₂]
  refine (Finset.sum_le_sum fun c _ => bond_psd h (c + x) (c + y) hQ).trans (le_of_eq ?_)
  rw [← tr2_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  have e (z : X) : ∑ c, mat hard M M (K2 hard (c + z) (c + z)) = (M : ℂ) • 1 := by
    rw [← K2_total]
    exact Equiv.sum_comp (Equiv.addRight z) fun u => mat hard M M (K2 hard u u)
  rw [e, e, ← two_smul ℂ ((M : ℂ) • (1 : Mat₂ hard M)), smul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, show (2 * (M : ℂ)) = ((2 * M : ℝ) : ℂ) by push_cast; rfl, tr2_smul]

end Hom

/-! ### Averages over all sectors -/

variable (hard) in
/-- Operators with exponentially bounded norms in the sectors. -/
def Tame (T : ∀ M, Mat₂ hard M) : Prop := EB fun M => ‖T M‖

section
variable {S T : ∀ M, Mat₂ hard M}
theorem Tame.add (hS : Tame hard S) (hT : Tame hard T) : Tame hard fun M => S M + T M :=
  (EB.add hS hT).mono fun _ => norm_add_le _ _
theorem Tame.mul (hS : Tame hard S) (hT : Tame hard T) : Tame hard fun M => S M * T M :=
  (EB.mul hS hT fun _ => norm_nonneg _).mono fun _ => norm_mul_le _ _
theorem Tame.smul (hS : Tame hard S) (c : ℂ) : Tame hard fun M => c • S M :=
  ((EB.const ‖c‖).mul hS fun _ => norm_nonneg _).mono fun _ => (norm_smul _ _).le
theorem Tame.anti (hS : Tame hard S) (hT : Tame hard T) : Tame hard fun M => antiComm (S M) (T M) :=
  (hS.mul hT).add (hT.mul hS)
theorem Tame.num (hS : Tame hard S) : Tame hard fun M => ((M : ℝ) : ℂ) • S M :=
  ((EB.of (A := 1) (B := 1) (f := fun M => (M : ℝ)) fun M => by
    have := Real.add_one_le_exp (M : ℝ)
    rw [one_mul, one_mul]
    linarith).mul hS fun _ => norm_nonneg _).mono fun M => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg M)]
end
theorem Tame.sum {ι : Type} (s : Finset ι) {T : ι → ∀ M, Mat₂ hard M} (hT : ∀ i ∈ s, Tame hard (T i)) :
    Tame hard fun M => ∑ i ∈ s, T i M := (EB.sum s hT).mono fun _ => norm_sum_le _ _
theorem Tame.one : Tame hard fun _ => 1 := (EB.const 1).mono fun M => by
  change ‖(1 : Mat₂ hard M)‖ ≤ 1
  rcases isEmpty_or_nonempty (Sector₂ hard M) with h | h
  · rw [Subsingleton.elim (1 : Mat₂ hard M) 0, norm_zero]; exact zero_le_one
  · rw [norm_one]
theorem Tame.K2 (x y : X) : Tame hard fun M => mat hard M M (Soft.K2 hard x y) := K2_EB x y
theorem Tame.Bm (c : X → ℝ) : Tame hard fun M => Soft.Bm hard c M :=
  Tame.sum _ fun u _ => Tame.smul (S := fun M => mat hard M M (E2 hard u u)) (E2_EB u u) _
theorem Tame.Ym (c : X → ℝ) : Tame hard fun M => Soft.Ym hard c M :=
  Tame.sum _ fun u _ => Tame.smul (S := fun M => mat hard M M (Soft.K2 hard u u)) (K2_EB u u) _
theorem Tame.qf (c d : X → ℝ) {T : ∀ M, Mat₂ hard M} (hT : Tame hard T) :
    Tame hard fun M => Soft.qf hard c d (T M) :=
  ((Tame.Bm c).anti ((Tame.Bm d).anti hT)).smul _

variable (w U v β) in
/-- The normalized average in two copies. -/
def av (T : ∀ M, Mat₂ hard M) : ℝ := (∑' M, tr2 w U v β (T M)) / Zp hard w U v β ^ 2

theorem Tame.summable (h : Sys w U β) {T : ∀ M, Mat₂ hard M} (hT : Tame hard T) :
    Summable fun M => tr2 w U v β (T M) :=
  (Complex.hasSum_re (trace_e2_summable (v := v) h hT).hasSum).summable

theorem av_of (h : Sys w U β) {T : ∀ M, Mat₂ hard M} {z : ℝ}
    (hs : HasSum (fun M => tr2 w U v β (T M)) (Zp hard w U v β ^ 2 * z)) : av w U v β T = z := by
  rw [av, hs.tsum_eq, mul_div_cancel_left₀ _ (pow_pos (Zp_pos h) 2).ne']

theorem av_hasSum (h : Sys w U β) {T : ∀ M, Mat₂ hard M} (hT : Tame hard T) :
    HasSum (fun M => tr2 w U v β (T M)) (Zp hard w U v β ^ 2 * av w U v β T) := by
  rw [av, mul_div_cancel₀ _ (pow_pos (Zp_pos h) 2).ne']
  exact (hT.summable h).hasSum

theorem av_mono (h : Sys w U β) {S T : ∀ M, Mat₂ hard M} (hS : Tame hard S) (hT : Tame hard T)
    (hle : ∀ M, tr2 w U v β (S M) ≤ tr2 w U v β (T M)) : av w U v β S ≤ av w U v β T :=
  div_le_div_of_nonneg_right ((hS.summable h).tsum_le_tsum hle (hT.summable h))
    (pow_pos (Zp_pos h) 2).le

theorem av_nonneg (h : Sys w U β) {T : ∀ M, Mat₂ hard M} (hT : ∀ M, Cone.Nn (T M)) :
    0 ≤ av w U v β T :=
  div_nonneg (tsum_nonneg fun M => tr2_nonneg h (hT M)) (pow_pos (Zp_pos h) 2).le

theorem av_add (h : Sys w U β) {S T : ∀ M, Mat₂ hard M} (hS : Tame hard S) (hT : Tame hard T) :
    av w U v β (fun M => S M + T M) = av w U v β S + av w U v β T := by
  refine av_of h ?_
  rw [mul_add]
  exact ((av_hasSum h hS).add (av_hasSum h hT)).congr_fun fun M => tr2_add _ _

theorem av_smul (h : Sys w U β) {T : ∀ M, Mat₂ hard M} (hT : Tame hard T) (r : ℝ) :
    av w U v β (fun M => (r : ℂ) • T M) = r * av w U v β T := by
  refine av_of h ?_
  rw [mul_left_comm]
  exact ((av_hasSum h hT).mul_left r).congr_fun fun M => tr2_smul _ _

theorem av_sum (h : Sys w U β) {ι : Type} (s : Finset ι) {T : ι → ∀ M, Mat₂ hard M}
    (hT : ∀ i ∈ s, Tame hard (T i)) :
    av w U v β (fun M => ∑ i ∈ s, T i M) = ∑ i ∈ s, av w U v β (T i) := by
  refine av_of h ?_
  rw [Finset.mul_sum]
  exact (hasSum_sum fun i hi => av_hasSum h (hT i hi)).congr_fun fun M => tr2_sum _ _

theorem Has2.av (h : Sys w U β) {O : Op2 X} {z : ℂ} (hO : Has2 hard w U v β O z) :
    av w U v β (fun M => mat hard M M O) = z.re / Zp hard w U v β ^ 2 := by
  refine av_of h ?_
  rw [mul_div_cancel₀ _ (pow_pos (Zp_pos h) 2).ne']
  exact Complex.hasSum_re hO

/-- The mean of a bond in two copies. -/
theorem av_K2 (h : Sys w U β) (x y : X) :
    av w U v β (fun M => mat hard M M (K2 hard x y)) = 2 * corr hard w U v β x y := by
  have hz := (Zp_pos (hard := hard) (v := v) h).ne'
  have b := EntB.rl (hard := hard) x y
  have := (Has2.ten (hard := hard) (v := v) h b EntB.one).add (Has2.ten h EntB.one b)
  rw [ev_one h, ev_rl h] at this
  have h₂ := Has2.av (O := K2 hard x y) h this
  rw [h₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  field_simp
  ring

/-! ### The square of the total exchange, weighted by the particle number -/

variable (hard w U v β) in
/-- The expectation of a word times the number operator. -/
def evN (S : Op1 X) : ℂ := ∑ z, ev hard w U v β (S * nu hard z)

theorem ten_total (h : Sys w U β) {S T : Op1 X} (hS : EntB S) (hT : EntB T) :
    Has2 hard w U v β (ten S T * ∑ z, K2 hard z z)
      (evN hard w U v β S * ev hard w U v β T + ev hard w U v β S * evN hard w U v β T) := by
  have hz (z : X) : Has2 hard w U v β (ten S T * K2 hard z z)
      (ev hard w U v β (S * nu hard z) * ev hard w U v β T +
        ev hard w U v β S * ev hard w U v β (T * nu hard z)) := by
    have e : ten S T * K2 hard z z = ten (S * nu hard z) T + ten S (T * nu hard z) := by
      have hK : K2 hard z z = ten (nu hard z) 1 + ten 1 (nu hard z) := rfl
      rw [hK, mul_add, ten_mul, ten_mul, mul_one, mul_one]
    rw [e]
    exact (Has2.ten h (hS.hop z z) hT).add (Has2.ten h hS (hT.hop z z))
  have := Has2.sum Finset.univ fun z _ => hz z
  rw [Finset.mul_sum, evN, evN, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact this

theorem evN_shift {S : Op1 X} {k k' : ℕ} (hS : Sh1 hard S k k') (hk : k ≠ k') :
    evN hard w U v β S = 0 := Finset.sum_eq_zero fun z _ => ev_shift (hS.mul (Sh1.nu' z)) (by omega)

theorem evN_rl (h : Sys w U β) (x y : X) : (evN hard w U v β (rai hard x * low hard y)).re =
    Zp hard w U v β * corrN hard w U v β x y := by
  rw [evN, Complex.re_sum, corrN_eq h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [corr3, mul_div_cancel₀ _ (Zp_pos h).ne']

omit [Fintype X] in
theorem low_rai_self (u : X) : ∃ s : ℝ, s ≤ 1 ∧ low hard u * rai hard u = 1 + (s : ℂ) • nu hard u := by
  cases hu : hard u
  · exact ⟨1, le_rfl, by rw [ccr hard hu, Complex.ofReal_one, one_smul, add_comm]; rfl⟩
  · refine ⟨-1, by norm_num, ?_⟩
    rw [car hard hu, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, ← sub_eq_add_neg]
    rfl

variable (hard w U v β) in
/-- The value of `m_u m_v N_tot`. -/
def sqv (u y : X) : ℝ := (2 * (evN hard w U v β (rai hard u * low hard y) *
  ev hard w U v β (low hard u * rai hard y) + ev hard w U v β (rai hard u * low hard y) *
  evN hard w U v β (low hard u * rai hard y))).re / Zp hard w U v β ^ 2

theorem sqv_has (h : Sys w U β) (u y : X) :
    av w U v β (fun M => mat hard M M (E2 hard u u * E2 hard y y * ∑ z, K2 hard z z)) =
      sqv hard w U v β u y := by
  have e : E2 hard u u * E2 hard y y * ∑ z, K2 hard z z =
      (ten (rai hard u * rai hard y) (low hard u * low hard y) * ∑ z, K2 hard z z +
        ten (rai hard u * low hard y) (low hard u * rai hard y) * ∑ z, K2 hard z z) +
      (ten (low hard u * rai hard y) (rai hard u * low hard y) * ∑ z, K2 hard z z +
        ten (low hard u * low hard y) (rai hard u * rai hard y) * ∑ z, K2 hard z z) := by
    rw [E2, E2]
    simp only [mul_add, add_mul, ten_mul]
    abel
  have a₁ : EntB (rai hard u * rai hard y) := (EntB.rai u).mul_rai y
  have a₂ : EntB (low hard u * low hard y) := (EntB.low u).mul_low y
  have a₃ := EntB.rl (hard := hard) u y
  have a₄ := EntB.lr (hard := hard) u y
  have hs := ((ten_total (hard := hard) (v := v) h a₁ a₂).add (ten_total h a₃ a₄)).add
    ((ten_total h a₄ a₃).add (ten_total h a₂ a₁))
  rw [← e] at hs
  rw [Has2.av h hs, sqv]
  have s₁ : Sh1 hard (rai hard u * rai hard y) (0 + 0) (1 + 1) := (Sh1.rai u).mul (Sh1.rai y)
  have s₂ : Sh1 hard (low hard u * low hard y) (1 + 1) (0 + 0) := (Sh1.low u).mul (Sh1.low y)
  rw [ev_shift s₁ (by omega), ev_shift s₂ (by omega), evN_shift s₁ (by omega),
    evN_shift s₂ (by omega)]
  congr 2
  ring

theorem corrN_nonneg (h : Sys w U β) (x y : X) : 0 ≤ corrN hard w U v β x y := by
  rw [corrN_eq h]
  exact Finset.sum_nonneg fun u _ => corr3_nonneg h x y u

theorem sqv_ne (h : Sys w U β) {u y : X} (hne : u ≠ y) (hN : corrN hard w U v β y u = corrN hard w U v β u y) :
    sqv hard w U v β u y = 4 * corrN hard w U v β u y * corr hard w U v β u y := by
  have hz := (Zp_pos (hard := hard) (v := v) h).ne'
  rw [sqv, low_rai hard hne, ev_rl h, ev_rl h,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re,
    Complex.re_mul_ofReal, Complex.re_ofReal_mul, evN_rl h, evN_rl h, corr_symm h y u, hN]
  field_simp
  ring

theorem sqv_self (h : Sys w U β) (u : X) : sqv hard w U v β u u ≤
    4 * corrN hard w U v β u u * corr hard w U v β u u +
      2 * (corrN hard w U v β u u + corr hard w U v β u u * ∑ z, corr hard w U v β z z) := by
  have hz := Zp_pos (hard := hard) (v := v) h
  obtain ⟨s, hs, e⟩ := low_rai_self (hard := hard) u
  have b := EntB.nu (hard := hard) u
  have e₁ : ev hard w U v β (low hard u * rai hard u) =
      ((Zp hard w U v β * (1 + s * corr hard w U v β u u) : ℝ) : ℂ) := by
    rw [e, ev_add h EntB.one (b.smul _), ev_smul h b, ev_one h, nu, ev_rl h]
    push_cast
    ring
  have e₂ : (evN hard w U v β (low hard u * rai hard u)).re =
      Zp hard w U v β * (∑ z, corr hard w U v β z z + s * corrN hard w U v β u u) := by
    have h₁ (z : X) : ev hard w U v β (low hard u * rai hard u * nu hard z) =
        ev hard w U v β (nu hard z) + (s : ℂ) * ev hard w U v β (rai hard u * low hard u * nu hard z) := by
      have b' : EntB (nu hard u * nu hard z) := b.hop z z
      rw [e, add_mul, one_mul, smul_mul_assoc, ev_add h (EntB.nu z) (b'.smul _), ev_smul h b']
      rfl
    rw [evN]
    simp only [h₁]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.re_ofReal_mul]
    have h₂ := evN_rl (hard := hard) (v := v) h u u
    rw [evN] at h₂
    rw [h₂, Complex.re_sum, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [nu, ev_rl h, Complex.ofReal_re]
    · ring
  rw [sqv, e₁, ev_rl h, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, evN_rl h, e₂,
    div_le_iff₀ (by positivity)]
  have hc := mul_nonneg (corrN_nonneg (hard := hard) (v := v) h u u)
    (corr_nonneg (hard := hard) (v := v) h u u)
  have : 0 ≤ (1 - s) * (corrN hard w U v β u u * corr hard w U v β u u) * Zp hard w U v β ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hc) (by positivity)
  nlinarith

end Bec.Soft

#print axioms Bec.Soft.bond_average
#print axioms Bec.Soft.sqv_self
