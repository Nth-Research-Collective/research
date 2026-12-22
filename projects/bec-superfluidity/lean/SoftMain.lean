import SoftTotals

/-! The flow inequality with soft and hard-core sites. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone SecondVar Pairing

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {a : X → X → ℝ} {β : ℝ} {j : X → X → X → ℝ}

/-! ### The curvature -/

theorem Gd_zero (k : ℕ) (N : ℕ) : Gd w a β hard k 0 N =
    fun p q => ∑ x, ∑ y, ((β * w x y : ℝ) : ℂ) * hop x y p.1 q.1 * ((a x y : ℂ) * Complex.I) ^ k := by
  ext p q
  rw [Gd, GibbsPath.phaseJet, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Kg, Matrix.smul_apply, block, smul_eq_mul, GibbsPath.phase, zero_mul, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one]

theorem Gd_one (N : ℕ) : Gd w a β hard 1 0 N = (Complex.I * β) • block (J0 w a) N := by
  rw [Gd_zero]
  ext p q
  rw [Matrix.smul_apply, block, J0, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

theorem Gd_two (N : ℕ) : Gd w a β hard 2 0 N = (-β : ℂ) • block (P0 w a) N := by
  rw [Gd_zero]
  ext p q
  rw [Matrix.smul_apply, block, P0, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

theorem trace_J0_zero (h : Sys w U β) (ha : IsAntisymm a) (N : ℕ) :
    trace (eK w U v β hard N * block (J0 w a) N) = 0 := by
  have := trace_transpose_swap (hard := hard) (v := v) h N (block (J0 w a) N)
  rw [J0_anti h ha, Matrix.mul_neg, trace_neg] at this
  exact self_eq_neg.mp this.symm

theorem ZN1_zero (h : Sys w U β) (ha : IsAntisymm a) (N : ℕ) : ZN1 w U v a β hard 0 N = 0 := by
  rw [ZN1, Gd_one, TraceDerivatives.realTrace_apply, Matrix.mul_smul, trace_smul,
    ← block_T0 w U v a β]
  have := trace_J0_zero (hard := hard) (v := v) h ha N
  rw [eK] at this
  rw [this, smul_zero, Complex.zero_re]

theorem ZN2_zero (N : ℕ) : ZN2 w U v a β hard 0 N =
    -β * (trace (eK w U v β hard N * block (P0 w a) N)).re -
      β ^ 2 * (pair (block (T0 w U v β) N) (block (hard := hard) (J0 w a) N) (block (J0 w a) N)).re := by
  have e : trace (TraceDerivatives.kernel (G1 w U v a β hard 0 N) (G1 w U v a β hard 0 N)
      (Gd w a β hard 1 0 N) * Gd w a β hard 1 0 N) =
      ((-(β ^ 2) : ℝ) : ℂ) * pair (block (hard := hard) (T0 w U v β) N) (block (J0 w a) N)
        (block (J0 w a) N) := by
    change pair _ (Gd w a β hard 1 0 N) (Gd w a β hard 1 0 N) = _
    rw [Gd_one, pair_smul_left, pair_smul_right, ← block_T0 w U v a β]
    push_cast
    linear_combination (β : ℂ) ^ 2 * pair (block (hard := hard) (T0 w U v β) N) (block (J0 w a) N)
      (block (J0 w a) N) * Complex.I_mul_I
  rw [ZN2, TraceDerivatives.realTrace_apply, trace_add, e, Complex.add_re, Complex.re_ofReal_mul,
    Gd_two, Matrix.mul_smul, trace_smul, smul_eq_mul, ← block_T0 w U v a β,
    show (-β : ℂ) = ((-β : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [eK]
  ring

theorem curvature_eq (h : Sys w U β) (ha : IsAntisymm a) :
    curvature hard w U v a β * Zp hard w U v β =
      (tt w U v β (P0 w a : Config hard → Config hard → ℂ)).re +
        β * (kt w U v a β (J0 w a : Config hard → Config hard → ℂ)).re := by
  have hz := Zp_pos (hard := hard) (v := v) h
  have hv : ∑' N, ZN2 w U v a β hard 0 N =
      -β * (tt w U v β (P0 w a : Config hard → Config hard → ℂ)).re -
        β ^ 2 * (kt w U v a β (J0 w a : Config hard → Config hard → ℂ)).re := by
    have h₁ := (Complex.hasSum_re (tt_hasSum (hard := hard) (v := v) h (mild_P0 w a))).mul_left (-β)
    have h₂ := (Complex.hasSum_re (kt_hasSum (hard := hard) (v := v) (a := a) h
      (mild_J0 w a))).mul_left (β ^ 2)
    rw [← (h₁.sub h₂).tsum_eq]
    exact tsum_congr ZN2_zero
  have h₀ : deriv (partition hard w U v a β) 0 = 0 := by
    rw [deriv_partition h]
    exact (tsum_congr fun N => ZN1_zero h ha N).trans tsum_zero
  have hd := GibbsPath.hasDerivAt_deriv_mul_log_of_stationary (c := -(1 / β))
    (fun s => (hasDerivAt_partition' (hard := hard) (v := v) (a := a) h s).differentiableAt)
    (partition_pos h ha 0).ne' h₀ (hasDerivAt_deriv_partition' h 0)
  rw [curvature, hd.deriv, hv, Zp_eq]
  have hb := h.hb.ne'
  field_simp
  ring

/-! ### The anchor weights -/

variable (hard w U v β j) in
def cw (u x y : X) : ℝ := j u x y / (w x y * symmCorr hard w U v β x u * symmCorr hard w U v β y u)

theorem anchorOp_eq (x y : X) (M : ℕ) :
    anchorOp hard w U v β j x y M = anch (cw hard w U v β j) hard x y M := by
  rw [anchorOp, anch]
  exact Finset.sum_congr rfl fun u _ => by rw [block₂_exchange]; rfl

theorem costTerm_eq (x y : X) (M : ℕ) : costTerm hard w U v β j x y M =
    (trace (e2 w U v β hard M * ((1 / 4 : ℂ) • antiComm (anch (cw hard w U v β j) hard x y M)
      (antiComm (anch (cw hard w U v β j) hard x y M) (mat hard M M (K2 hard x y)))))).re := by
  rw [costTerm, anchorOp_eq, block₂_hop]
  rfl

theorem costTerm_summable (h : Sys w U β) (x y : X) :
    Summable fun M => costTerm hard w U v β j x y M := by
  simp only [costTerm_eq]
  have hA := anch_EB (hard := hard) (cw hard w U v β j) x y
  have hs : EB fun M => ‖(1 / 4 : ℂ) • antiComm (anch (cw hard w U v β j) hard x y M)
      (antiComm (anch (cw hard w U v β j) hard x y M) (mat hard M M (K2 hard x y)))‖ :=
    ((EB.const ‖(1 / 4 : ℂ)‖).mul (antiComm_EB hA (antiComm_EB hA (K2_EB x y)))
      fun M => norm_nonneg _).mono fun M => (norm_smul _ _).le
  exact (Complex.hasSum_re (trace_e2_summable (v := v) h hs).hasSum).summable

theorem half_anch (c : X → X → X → ℝ) (x y : X) (M : ℕ)
    (Q : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    (1 / 2 : ℂ) • antiComm (anch c hard x y M) Q =
      ∑ u, (c u x y : ℂ) • ((1 / 2 : ℂ) • antiComm (mat hard M M (E2 hard u u)) Q) := by
  rw [anch, antiComm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm]
  rfl

/-- The flow couples to the exchange term with the value of the flow alone. -/
theorem quadX_hasSum (h : Sys w U β)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
    (hj : ∀ u x y, w x y = 0 → j u x y = 0) :
    HasSum (fun M => trace (e2 w U v β hard M * quadX w a (cw hard w U v β j) hard M))
      ((2 * Zp hard w U v β ^ 2 * ∑ u, ∑ x, ∑ y, a x y * j u x y : ℝ) : ℂ) := by
  have hs : HasSum (fun M => ∑ x, ∑ y, ∑ u, ((w x y * a x y * cw hard w U v β j u x y : ℝ) : ℂ) *
      trace (e2 w U v β hard M * ((1 / 2 : ℂ) •
        antiComm (mat hard M M (E2 hard u u)) (mat hard M M (E2 hard x y)))))
      (∑ x, ∑ y, ∑ u, ((2 * Zp hard w U v β ^ 2 * (a x y * j u x y) : ℝ) : ℂ)) := by
    refine hasSum_sum fun x _ => hasSum_sum fun y _ => hasSum_sum fun u _ => ?_
    by_cases hw : w x y = 0
    · simp only [hw, hj u x y hw, zero_mul, mul_zero, Complex.ofReal_zero]
      exact hasSum_zero
    · have hxy : x ≠ y := fun e => hw (by rw [e, h.hd])
      refine (congrArg (HasSum _) ?_).mp ((value_hasSum (v := v) h hxy u).mul_left _)
      rw [← Complex.ofReal_mul]
      congr 1
      have h₁ := (symmCorr_pos (hard := hard) (v := v) h hc x u).ne'
      have h₂ := (symmCorr_pos (hard := hard) (v := v) h hc y u).ne'
      rw [cw]
      field_simp
  refine (congrArg (HasSum _) ?_).mp (hs.congr_fun fun M => ?_)
  · rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  · rw [quadX, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [half_anch, Finset.smul_sum, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    push_cast
    ring

/-- The mixed pairing cancels because the anchor flows have no divergence. -/
theorem mixed_total (h : Sys w U β) (ha : IsAntisymm a)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
    (hj₀ : ∀ u, IsAntisymm (j u)) (hj : ∀ u x y, w x y = 0 → j u x y = 0)
    (hdiv : ∀ u x, ∑ y, j u x y = 0) :
    HasSum (fun M => pair (A2 w U v β hard M) (curA w a hard M)
      (curB w (cw hard w U v β j) hard M)) 0 := by
  have hs : HasSum (fun M => ∑ x, ∑ y, ∑ u, ((w x y * cw hard w U v β j u x y : ℝ) : ℂ) *
      pair (A2 w U v β hard M) (curA w a hard M) ((1 / 2 : ℂ) •
        antiComm (mat hard M M (E2 hard u u)) (mat hard M M (E2 hard x y))))
      (∑ x, ∑ y, ∑ u, 2 * Zp hard w U v β * (
        (j u x y : ℂ) * (kt w U v a β (hop (hard := hard) u y) / symmCorr hard w U v β y u) +
        (j u x y : ℂ) * (kt w U v a β (hop (hard := hard) x u) / symmCorr hard w U v β x u))) := by
    refine hasSum_sum fun x _ => hasSum_sum fun y _ => hasSum_sum fun u _ => ?_
    by_cases hw : w x y = 0
    · simp only [hw, hj u x y hw, zero_mul, Complex.ofReal_zero, add_zero, mul_zero]
      exact hasSum_zero
    · refine (congrArg (HasSum _) ?_).mp ((mixed_hasSum (v := v) h ha u x y).mul_left _)
      have h₁ : (symmCorr hard w U v β x u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (symmCorr_pos (hard := hard) (v := v) h hc x u).ne'
      have h₂ : (symmCorr hard w U v β y u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (symmCorr_pos (hard := hard) (v := v) h hc y u).ne'
      have h₃ : (w x y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
      rw [cw]
      push_cast
      field_simp
  refine (congrArg (HasSum _) ?_).mp (hs.congr_fun fun M => ?_)
  · have hdiv' (u y : X) : ∑ x, (j u x y : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, Finset.sum_congr rfl fun x _ => hj₀ u y x, Finset.sum_neg_distrib,
        hdiv, neg_zero, Complex.ofReal_zero]
    have hdiv'' (u x : X) : ∑ y, (j u x y : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hdiv, Complex.ofReal_zero]
    simp only [mul_add, Finset.sum_add_distrib]
    have z₁ : ∑ x, ∑ y, ∑ u, 2 * (Zp hard w U v β : ℂ) * ((j u x y : ℂ) *
        (kt w U v a β (hop (hard := hard) u y) / symmCorr hard w U v β y u)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, hdiv', zero_mul, mul_zero]
    have z₂ : ∑ x, ∑ y, ∑ u, 2 * (Zp hard w U v β : ℂ) * ((j u x y : ℂ) *
        (kt w U v a β (hop (hard := hard) x u) / symmCorr hard w U v β x u)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, hdiv'', zero_mul, mul_zero]
    rw [z₁, z₂, add_zero]
  · have ps {ι : Type} (s : Finset ι) (A Y : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ)
        (f : ι → Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
        pair A Y (∑ i ∈ s, f i) = ∑ i ∈ s, pair A Y (f i) := by
      unfold pair
      rw [Finset.mul_sum, trace_sum]
    rw [curB, ps]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ps]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [half_anch, Finset.smul_sum, ps]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_smul, pair_smul_right]
    push_cast
    ring

/-! ### Symmetry of the two-copy operators -/

theorem K2_star (x y : X) (M : ℕ) :
    (mat hard M M (K2 hard x y))ᴴ = mat hard M M (K2 hard y x) := by
  ext p q
  rw [Matrix.conjTranspose_apply, ← block₂_hop, ← block₂_hop, block₂, block₂, double, double]
  have hr (p q : Config hard) : star (hop x y q p) = hop y x p q := by
    rw [hop_symm x y]
    exact Complex.conj_eq_iff_im.mpr (Complex.le_def.mp (hop_nonneg y x p q)).2.symm
  rw [star_add, star_mul', star_mul', hr, hr]
  congr 1 <;> congr 1
  · by_cases e : p.1.2 = q.1.2
    · simp [e]
    · simp [e, Ne.symm e]
  · by_cases e : p.1.1 = q.1.1
    · simp [e]
    · simp [e, Ne.symm e]

theorem E2_star (x y : X) (M : ℕ) :
    (mat hard M M (E2 hard x y))ᴴ = mat hard M M (E2 hard y x) := by
  refine mat_star (fun p q => ?_) M M
  rw [E2, E2, ent_add, ent_add, star_add, ent_ten, ent_ten, ent_ten, ent_ten, star_mul', star_mul',
    ← star_low, ← star_rai, ← star_low, ← star_rai]
  ring

theorem A2_herm (h : Sys w U β) (M : ℕ) : (A2 w U v β hard M).IsHermitian := by
  rw [Matrix.IsHermitian, A2, block₂_ham, conjTranspose_smul, conjTranspose_add, conjTranspose_neg]
  congr 1
  · simp
  · congr 1
    · congr 1
      rw [hopSum, conjTranspose_sum, Finset.sum_congr rfl fun x _ => conjTranspose_sum _ _,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [conjTranspose_smul, K2_star, h.hs]
      congr 1
      exact Complex.conj_ofReal _
    · rw [diagonal_conjTranspose]
      congr 1
      funext p
      exact Complex.conj_ofReal _

theorem anch_star (c : X → X → X → ℝ) (x y : X) (M : ℕ) :
    (anch c hard x y M)ᴴ = anch c hard x y M := by
  rw [anch, conjTranspose_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conjTranspose_smul, E2_star]
  congr 1
  exact Complex.conj_ofReal _

theorem curB_star (h : Sys w U β) (hj₀ : ∀ u, IsAntisymm (j u)) (M : ℕ) :
    (curB w (cw hard w U v β j) hard M)ᴴ = -curB w (cw hard w U v β j) hard M := by
  have hanti (x y : X) : anch (cw hard w U v β j) hard x y M =
      -anch (cw hard w U v β j) hard y x M := by
    rw [anch, anch, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have : cw hard w U v β j u x y = -cw hard w U v β j u y x := by
      rw [cw, cw, hj₀ u y x, h.hs x y, neg_div]
      congr 2
      ring
    rw [this, Complex.ofReal_neg, neg_smul]
  rw [curB, conjTranspose_sum, Finset.sum_congr rfl fun x _ => conjTranspose_sum _ _,
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_smul, conjTranspose_smul, antiComm, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, anch_star, E2_star, hanti y x, h.hs y x, antiComm]
  have e₁ : star (w x y : ℂ) = w x y := Complex.conj_ofReal _
  have e₂ : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [e₁, e₂, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, smul_neg, smul_neg, add_comm]

/-! ### The main theorem -/

theorem e2_trace_hasSum (h : Sys w U β) :
    HasSum (fun M => (trace (heat₂ hard w U v β M)).re) (Zp hard w U v β ^ 2) := by
  have hs := Complex.hasSum_re (trace_e2_hasSum (hard := hard) (v := v) h mild_del mild_del)
  rw [tt_del h, ← Complex.ofReal_mul, Complex.ofReal_re, ← pow_two] at hs
  refine hs.congr_fun fun M => ?_
  have e : block₂ (hard := hard) (ker2 del del) M = 1 := by
    ext p q
    rw [block₂, ker2, del, del, Matrix.one_apply]
    by_cases hp : p = q
    · simp [hp]
    · rw [if_neg hp]
      by_cases h₁ : p.1.1 = q.1.1
      · have h₂ : p.1.2 ≠ q.1.2 := fun h₂ => hp (Subtype.ext (Prod.ext h₁ h₂))
        rw [if_neg h₂, mul_zero]
      · rw [if_neg h₁, zero_mul]
  rw [e, Matrix.mul_one]
  rfl

theorem cost_total (h : Sys w U β) :
    HasSum (fun M => (trace (e2 w U v β hard M * quadB w (cw hard w U v β j) hard M)).re)
      (Zp hard w U v β ^ 2 * flowCost hard w U v β j) := by
  have hs : HasSum (fun M => ∑ x, ∑ y, w x y * costTerm hard w U v β j x y M)
      (∑ x, ∑ y, w x y * ∑' M, costTerm hard w U v β j x y M) :=
    hasSum_sum fun x _ => hasSum_sum fun y _ => (costTerm_summable h x y).hasSum.mul_left _
  refine (congrArg (HasSum _) ?_).mp (hs.congr_fun fun M => ?_)
  · have hz := (Zp_pos (hard := hard) (v := v) h).ne'
    rw [flowCost, (e2_trace_hasSum h).tsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp
  · rw [quadB, Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, costTerm_eq]

theorem flow_inequality_soft (h : Sys w U β)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) (ha : IsAntisymm a)
    (hj₀ : ∀ u, IsAntisymm (j u)) (hj : ∀ u x y, w x y = 0 → j u x y = 0)
    (hdiv : ∀ u x, ∑ y, j u x y = 0) :
    curvature hard w U v a β * flowCost hard w U v β j ≥
      2 * (∑ u, ∑ x, ∑ y, a x y * j u x y) ^ 2 := by
  set L := ∑ u, ∑ x, ∑ y, a x y * j u x y with hL
  set Z := Zp hard w U v β with hZ
  have hz : 0 < Z := Zp_pos h
  have hb := h.hb
  let c := cw hard w U v β j
  have s₁ := Complex.hasSum_re (double_hasSum (hard := hard) (v := v) h (mild_P0 w a))
  have s₂ := Complex.hasSum_re (current_hasSum (hard := hard) (v := v) h ha)
  have s₃ := Complex.hasSum_re (quadX_hasSum (hard := hard) (v := v) (a := a) h hc hj)
  have s₄ := Complex.hasSum_re (mixed_total (hard := hard) (v := v) h ha hc hj₀ hj hdiv)
  have s₅ := cost_total (hard := hard) (v := v) (j := j) h
  have r (z : ℂ) : (2 * (Z : ℂ) * z).re = 2 * Z * z.re := by
    rw [show (2 * (Z : ℂ)) = ((2 * Z : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [r] at s₁ s₂
  rw [Complex.ofReal_re] at s₃
  have hcurv := curvature_eq (hard := hard) (v := v) h ha
  have main (τ : ℝ) : 0 ≤ 2 * curvature hard w U v a β * (τ * τ) + 4 * L * τ +
      flowCost hard w U v β j := by
    have tot := ((s₁.mul_left (β * τ ^ 2)).add ((s₃.mul_left (2 * β * τ)).add
      (s₅.mul_left β))).add ((s₂.mul_left (β ^ 2 * τ ^ 2)).add (s₄.mul_left (2 * β ^ 2 * τ)))
    have hn := tot.nonneg fun M => by
      have hq := level_quadratic (hard := hard) w U v β a c hb.le h.hw h.hd
        (fun x => (h.hU x).le) τ 1 M
      have hB := pair_self_nonpos (A2_herm (hard := hard) (v := v) h M)
        (curB_star (hard := hard) (v := v) h hj₀ M)
      have e₁ : (pair (A2 w U v β hard M) ((τ : ℂ) • curA w a hard M + ((1 : ℝ) : ℂ) • curB w c hard M)
          ((τ : ℂ) • curA w a hard M + ((1 : ℝ) : ℂ) • curB w c hard M)).re =
          τ ^ 2 * (pair (A2 w U v β hard M) (curA w a hard M) (curA w a hard M)).re +
          2 * τ * (pair (A2 w U v β hard M) (curA w a hard M) (curB w c hard M)).re +
          (pair (A2 w U v β hard M) (curB w c hard M) (curB w c hard M)).re := by
        rw [Complex.ofReal_one, one_smul, pair_add_left, pair_add_right, pair_add_right,
          pair_smul_left, pair_smul_left, pair_smul_right, pair_smul_right,
          pair_symm _ (curB w c hard M) (curA w a hard M)]
        simp only [Complex.add_re, Complex.re_ofReal_mul]
        ring
      have e₂ : (trace (NormedSpace.exp (A2 w U v β hard M) * (((τ ^ 2 : ℝ) : ℂ) • quadA w a hard M +
          ((2 * τ * 1 : ℝ) : ℂ) • quadX w a c hard M + (((1 : ℝ) ^ 2 : ℝ) : ℂ) • quadB w c hard M))).re =
          τ ^ 2 * (trace (e2 w U v β hard M * block₂ (double (P0 w a)) M)).re +
          2 * τ * (trace (e2 w U v β hard M * quadX w a c hard M)).re +
          (trace (e2 w U v β hard M * quadB w c hard M)).re := by
        rw [quadA_eq, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, trace_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        simp only [e2]
        ring
      rw [e₁, e₂] at hq
      have hB' := mul_nonneg (sq_nonneg β) (neg_nonneg.mpr hB)
      change 0 ≤ β ^ 2 * -(pair (A2 w U v β hard M) (curB w c hard M) (curB w c hard M)).re at hB'
      linarith
    rw [Complex.zero_re, mul_zero, add_zero] at hn
    have key : 0 ≤ (β * Z ^ 2) * (2 * curvature hard w U v a β * (τ * τ) + 4 * L * τ +
        flowCost hard w U v β j) := by
      refine hn.trans (le_of_eq ?_)
      linear_combination (-(2 * β * Z * τ ^ 2)) * hcurv
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp key
  have hdisc := discrim_le_zero main
  rw [discrim] at hdisc
  nlinarith

theorem wellPosed (h : Sys w U β)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) (ha : IsAntisymm a) :
    WellPosed hard w U v β a j := by
  refine ⟨fun s => ?_, partition_pos h ha,
    fun s => (hasDerivAt_partition' h s).differentiableAt,
    (hasDerivAt_deriv_partition' h 0).differentiableAt, fun x y => ?_, fun x y _ => corr_pos h hc x y,
    (e2_trace_hasSum h).summable, costTerm_summable h⟩
  · have := ZN_summable (hard := hard) (v := v) (a := a) h s
    simp only [ZN, G1_eq] at this
    exact this
  · exact (tt_real (hard := hard) (v := v) h (mild_hop x y) (hop_nonneg x y)).2.2

/-- The frozen statement with soft and hard-core sites. -/
theorem folding : ChallengeSoft.folding := by
  intro X _ _ hard w U v β hb hU hw hs hd hc a j ha hj₀ hj hdiv
  have h : Sys w U β := ⟨hb, hU, hw, hs, hd⟩
  exact ⟨wellPosed h hc ha, flow_inequality_soft h hc ha hj₀ hj hdiv⟩

end Bec.Soft

#print axioms Bec.Soft.folding
