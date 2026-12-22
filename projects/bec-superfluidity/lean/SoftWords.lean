import SoftTotals

/-! Expectations of ladder words, and the product inequality for soft and hard-core sites. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

/-! ### Mild operators -/

omit [DecidableEq X] in
theorem EntB.of_le {T : Op1 X} {A B : ℝ} (hA : 0 ≤ A) (h : ∀ p q, ‖ent T p q‖ ≤ A * Real.exp (B * num q)) :
    EntB T := by
  refine ⟨max A |B|, le_max_of_le_left hA, fun p q => (h p q).trans ?_⟩
  have h₁ : B ≤ max A |B| := (le_abs_self B).trans (le_max_right _ _)
  have h₂ : (0 : ℝ) ≤ num q := Nat.cast_nonneg _
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁ h₂))
    (Real.exp_pos _).le (hA.trans (le_max_left _ _))

omit [DecidableEq X] in
theorem EntB.add {S T : Op1 X} (hS : EntB S) (hT : EntB T) : EntB (S + T) := by
  obtain ⟨K, k₀, k⟩ := hS
  obtain ⟨L, l₀, l⟩ := hT
  refine EntB.of_le (A := K + L) (B := max K L) (by positivity) fun p q => ?_
  rw [ent_add]
  have hq : (0 : ℝ) ≤ num q := Nat.cast_nonneg _
  have h₁ : Real.exp (K * num q) ≤ Real.exp (max K L * num q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)
  have h₂ : Real.exp (L * num q) ≤ Real.exp (max K L * num q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  calc _ ≤ K * Real.exp (K * num q) + L * Real.exp (L * num q) :=
        (norm_add_le _ _).trans (add_le_add (k p q) (l p q))
    _ ≤ K * Real.exp (max K L * num q) + L * Real.exp (max K L * num q) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ k₀) (mul_le_mul_of_nonneg_left h₂ l₀)
    _ = _ := by ring

omit [DecidableEq X] in
theorem EntB.smul {S : Op1 X} (hS : EntB S) (c : ℂ) : EntB (c • S) := by
  obtain ⟨K, k₀, k⟩ := hS
  refine EntB.of_le (A := ‖c‖ * K) (B := K) (by positivity) fun p q => ?_
  rw [ent_smul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (k p q) (norm_nonneg _)

omit [DecidableEq X] in
theorem EntB.zero : EntB (0 : Op1 X) := ⟨0, le_rfl, fun p q => by simp [ent_zero]⟩

omit [DecidableEq X] in
theorem EntB.sum {ι : Type} (s : Finset ι) {T : ι → Op1 X} (h : ∀ i, EntB (T i)) :
    EntB (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EntB.zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem EntB.hop {S : Op1 X} (hS : EntB S) (x y : X) : EntB (S * (Soft.rai hard x * Soft.low hard y)) := by
  rw [← mul_assoc]; exact (hS.mul_rai x).mul_low y
theorem EntB.rl (x y : X) : EntB (Soft.rai hard x * Soft.low hard y) := (EntB.rai x).mul_low y
theorem EntB.lr (x y : X) : EntB (Soft.low hard x * Soft.rai hard y) := (EntB.low x).mul_rai y
theorem EntB.nu (x : X) : EntB (Soft.nu hard x) := EntB.rl x x

/-! ### One copy -/

variable (hard w U v β) in
/-- The unnormalized expectation of a word. -/
def ev (S : Op1 X) : ℂ := tt w U v β (word hard S)

theorem ev_hasSum (h : Sys w U β) {S : Op1 X} (hS : EntB S) :
    HasSum (fun N => trace (eK w U v β hard N * block (word hard S) N)) (ev hard w U v β S) :=
  tt_hasSum h hS.mild

theorem ev_add (h : Sys w U β) {S T : Op1 X} (hS : EntB S) (hT : EntB T) :
    ev hard w U v β (S + T) = ev hard w U v β S + ev hard w U v β T :=
  tt_add h hS.mild hT.mild

theorem ev_smul (h : Sys w U β) {S : Op1 X} (hS : EntB S) (c : ℂ) :
    ev hard w U v β (c • S) = c * ev hard w U v β S := by
  refine (ev_hasSum h (hS.smul c)).unique (((ev_hasSum h hS).mul_left c).congr_fun fun N => ?_)
  rw [show block (word hard (c • S)) N = c • block (word hard S) N from rfl, Matrix.mul_smul,
    trace_smul, smul_eq_mul]

theorem ev_zero (h : Sys w U β) : ev hard w U v β 0 = 0 := by
  have := ev_smul (hard := hard) (v := v) h EntB.zero 0
  simpa using this

theorem ev_sum (h : Sys w U β) {ι : Type} (s : Finset ι) {T : ι → Op1 X} (hT : ∀ i, EntB (T i)) :
    ev hard w U v β (∑ i ∈ s, T i) = ∑ i ∈ s, ev hard w U v β (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ev_zero h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ev_add h (hT i) (EntB.sum s hT), ih]

theorem ev_shift {S : Op1 X} {k k' : ℕ} (hS : Sh1 hard S k k') (hk : k ≠ k') :
    ev hard w U v β S = 0 := wt_shift_zero _ fun p q hne => by
  have := (hS p.1 q.1 q.2 hne).2
  change num p.1 ≠ num q.1
  omega

theorem ev_one (h : Sys w U β) : ev hard w U v β 1 = (Zp hard w U v β : ℂ) := by
  rw [ev, ← del_eq, tt_del h]

theorem ev_rl (h : Sys w U β) (x y : X) : ev hard w U v β (rai hard x * low hard y) =
    ((Zp hard w U v β * corr hard w U v β x y : ℝ) : ℂ) := by
  rw [ev, ← hop_word, tt_hop h]

/-- Nonnegative words have nonnegative expectation. -/
theorem ev_nonneg (h : Sys w U β) {S : Op1 X} (hS : EntB S) (hp : Pos S) :
    0 ≤ ev hard w U v β S :=
  (ev_hasSum h hS).nonneg fun N => ((eK_nn h N).mul fun p q => hp p.1.1 q.1.1).trace

/-! ### Two copies -/

variable (hard w U v β) in
def Has2 (O : Op2 X) (z : ℂ) : Prop :=
  HasSum (fun M => trace (e2 w U v β hard M * mat hard M M O)) z

section
variable {O O' : Op2 X} {z z' : ℂ}

theorem Has2.add (h : Has2 hard w U v β O z) (h' : Has2 hard w U v β O' z') :
    Has2 hard w U v β (O + O') (z + z') :=
  (HasSum.add h h').congr_fun fun M => by rw [mat_add, Matrix.mul_add, trace_add]
theorem Has2.sub (h : Has2 hard w U v β O z) (h' : Has2 hard w U v β O' z') :
    Has2 hard w U v β (O - O') (z - z') :=
  (HasSum.sub h h').congr_fun fun M => by rw [mat_sub, Matrix.mul_sub, trace_sub]
theorem Has2.smul (h : Has2 hard w U v β O z) (c : ℂ) : Has2 hard w U v β (c • O) (c * z) :=
  (HasSum.mul_left c h).congr_fun fun M => by
    rw [mat_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
theorem Has2.sum {ι : Type} (s : Finset ι) {O : ι → Op2 X} {z : ι → ℂ}
    (h : ∀ i ∈ s, Has2 hard w U v β (O i) (z i)) : Has2 hard w U v β (∑ i ∈ s, O i) (∑ i ∈ s, z i) :=
  (hasSum_sum h).congr_fun fun M => by rw [mat_sum, Finset.mul_sum, trace_sum]
end

theorem Has2.ten (h : Sys w U β) {S T : Op1 X} (hS : EntB S) (hT : EntB T) :
    Has2 hard w U v β (ten S T) (ev hard w U v β S * ev hard w U v β T) :=
  (trace_e2_hasSum h hS.mild hT.mild).congr_fun fun M => by rw [mat_ten]; rfl

/-- A product operator with nonnegative folded entries has nonnegative trace. -/
theorem folded_trace_nonneg (h : Sys w U β) {M : ℕ} {O : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ}
    (hO : Nn (cj hard M O)) : 0 ≤ trace (e2 w U v β hard M * O) := by
  rw [e2, ← trace_exp_cj]
  exact ((folded_metzler w U v β h.hb.le h.hw (fun x => (h.hU x).le) M).exp.mul hO).trace

/-! ### The product inequality -/

theorem K2_sh (x y : X) : Sh hard (K2 hard x y) 0 0 :=
  (((Sh1.rai x).mul (Sh1.low y)).cancel.ten Sh1.one).add
    (Sh1.one.ten ((Sh1.rai x).mul (Sh1.low y)).cancel)

theorem cj_plus (x y : X) (M : ℕ) : cj hard M (mat hard M M (K2 hard x y + E2 hard x y)) =
    (2 : ℂ) • mat hard M M (Cd hard x * C hard y) := by
  rw [mat_add, map_add, cj_K2, cj_E2, mat_add, mat_sub]
  module
theorem cj_minus (x y : X) (M : ℕ) : cj hard M (mat hard M M (K2 hard x y - E2 hard x y)) =
    (2 : ℂ) • mat hard M M (Sd hard x * S hard y) := by
  rw [mat_sub, map_sub, cj_K2, cj_E2, mat_add, mat_sub]
  module

theorem product_nonneg (h : Sys w U β) (x y u : X) (M : ℕ) :
    0 ≤ trace (e2 w U v β hard M *
      mat hard M M ((K2 hard x y - E2 hard x y) * (K2 hard u u + E2 hard u u))) := by
  refine folded_trace_nonneg h ?_
  rw [← mat_mul _ ((K2_sh u u).add (E2_sh u u)) (M := M) (by omega), map_mul, cj_plus, cj_minus,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Nn.smul ((mat_nn ((Sd_pos x).mul (S_pos y)) M).mul (mat_nn ((Cd_pos u).mul (C_pos u)) M)) ?_
  norm_num

theorem product_has (h : Sys w U β) (x y u : X) :
    Has2 hard w U v β ((K2 hard x y - E2 hard x y) * (K2 hard u u + E2 hard u u))
      (2 * (ev hard w U v β (rai hard x * low hard y * nu hard u) * Zp hard w U v β +
        ev hard w U v β (rai hard x * low hard y) * ev hard w U v β (nu hard u) -
        ev hard w U v β (rai hard x * low hard u) * ev hard w U v β (low hard y * rai hard u))) := by
  have b₁ := EntB.rai (hard := hard) x
  have b₂ := EntB.low (hard := hard) y
  have b₃ := EntB.rl (hard := hard) x y
  have b₄ := EntB.nu (hard := hard) u
  have b₅ := EntB.one (X := X)
  have r₁ := Sh1.rai (hard := hard) x
  have r₂ := Sh1.low (hard := hard) y
  have r₃ := (Sh1.rai (hard := hard) x).mul (Sh1.low y)
  have e : (K2 hard x y - E2 hard x y) * (K2 hard u u + E2 hard u u) =
      ((ten (rai hard x * low hard y * nu hard u) 1 + ten (rai hard x * low hard y) (nu hard u)) +
        (ten (rai hard x * low hard y * rai hard u) (low hard u) +
          ten (rai hard x * low hard y * low hard u) (rai hard u))) +
      ((ten (nu hard u) (rai hard x * low hard y) + ten 1 (rai hard x * low hard y * nu hard u)) +
        (ten (rai hard u) (rai hard x * low hard y * low hard u) +
          ten (low hard u) (rai hard x * low hard y * rai hard u))) -
      (((ten (rai hard x * nu hard u) (low hard y) + ten (rai hard x) (low hard y * nu hard u)) +
        (ten (rai hard x * rai hard u) (low hard y * low hard u) +
          ten (rai hard x * low hard u) (low hard y * rai hard u))) +
      ((ten (low hard y * nu hard u) (rai hard x) + ten (low hard y) (rai hard x * nu hard u)) +
        (ten (low hard y * rai hard u) (rai hard x * low hard u) +
          ten (low hard y * low hard u) (rai hard x * rai hard u)))) := by
    have hK : K2 hard u u = ten (nu hard u) 1 + ten 1 (nu hard u) := rfl
    rw [hK, K2, E2, E2]
    simp only [mul_add, add_mul, sub_mul, ten_mul, one_mul, mul_one]
    abel
  rw [e]
  have P {S T : Op1 X} (hS : EntB S) (hT : EntB T) : Has2 hard w U v β (ten S T) _ :=
    Has2.ten h hS hT
  have ru {S : Op1 X} (hS : EntB S) : EntB (S * rai hard u) := hS.mul_rai u
  have lu {S : Op1 X} (hS : EntB S) : EntB (S * low hard u) := hS.mul_low u
  have nn {S : Op1 X} (hS : EntB S) : EntB (S * nu hard u) := hS.hop u u
  have c₁ := EntB.rai (hard := hard) u
  have c₂ := EntB.low (hard := hard) u
  have hs := ((((P (nn b₃) b₅).add (P b₃ b₄)).add ((P (ru b₃) c₂).add (P (lu b₃) c₁))).add
      (((P b₄ b₃).add (P b₅ (nn b₃))).add ((P c₁ (lu b₃)).add (P c₂ (ru b₃))))).sub
      ((((P (nn b₁) b₂).add (P b₁ (nn b₂))).add ((P (ru b₁) (lu b₂)).add (P (lu b₁) (ru b₂)))).add
      (((P (nn b₂) b₁).add (P b₂ (nn b₁))).add ((P (ru b₂) (lu b₁)).add (P (lu b₂) (ru b₁)))))
  refine (congrArg (Has2 hard w U v β _) ?_).mp hs
  have z₁ : ev hard w U v β (low hard u) = 0 := ev_shift (Sh1.low u) (by omega)
  have z₂ : ev hard w U v β (rai hard u) = 0 := ev_shift (Sh1.rai u) (by omega)
  have z₃ : ev hard w U v β (low hard y) = 0 := ev_shift r₂ (by omega)
  have z₄ : ev hard w U v β (rai hard x) = 0 := ev_shift r₁ (by omega)
  have z₅ : ev hard w U v β (low hard y * low hard u) = 0 :=
    ev_shift (r₂.mul (Sh1.low u)) (by omega)
  rw [z₁, z₂, z₃, z₄, z₅, ev_one h]
  ring

variable (hard w U v β) in
/-- `⟨b_x† b_y n_u⟩`. -/
def corr3 (x y u : X) : ℝ := (ev hard w U v β (rai hard x * low hard y * nu hard u)).re /
  Zp hard w U v β

/-- The product inequality. -/
theorem corr_product (h : Sys w U β) {x y u : X} (hy : y ≠ u) :
    corr hard w U v β x u * corr hard w U v β u y ≤
      corr3 hard w U v β x y u + corr hard w U v β u u * corr hard w U v β x y := by
  have hz := Zp_pos (hard := hard) (v := v) h
  have hs := (Complex.hasSum_re (product_has (hard := hard) (v := v) h x y u)).nonneg fun M =>
    (Complex.le_def.mp (product_nonneg (hard := hard) h x y u M)).1
  have hn : ev hard w U v β (nu hard u) = _ := ev_rl h u u
  rw [low_rai hard hy, ev_rl h x y, ev_rl h x u, ev_rl h u y, hn] at hs
  have e : (2 * (ev hard w U v β (rai hard x * low hard y * nu hard u) * (Zp hard w U v β : ℂ) +
      ((Zp hard w U v β * corr hard w U v β x y : ℝ) : ℂ) *
        ((Zp hard w U v β * corr hard w U v β u u : ℝ) : ℂ) -
      ((Zp hard w U v β * corr hard w U v β x u : ℝ) : ℂ) *
        ((Zp hard w U v β * corr hard w U v β u y : ℝ) : ℂ))).re =
      2 * Zp hard w U v β ^ 2 * (corr3 hard w U v β x y u +
        corr hard w U v β u u * corr hard w U v β x y -
        corr hard w U v β x u * corr hard w U v β u y) := by
    have e₁ : (ev hard w U v β (rai hard x * low hard y * nu hard u)).re =
        Zp hard w U v β * corr3 hard w U v β x y u := by
      rw [corr3, mul_div_cancel₀ _ hz.ne']
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, zero_mul, e₁]
    ring
  rw [e] at hs
  have := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * Zp hard w U v β ^ 2)).mp hs
  linarith

end Bec.Soft

#print axioms Bec.Soft.corr_product
