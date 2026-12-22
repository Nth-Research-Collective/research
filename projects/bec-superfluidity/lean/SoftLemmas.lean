import SoftLimit
import ChallengeLemmas

/-! The two lemmas of Section 4 as stated in the paper. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology ENNReal
open Matrix ChallengeSoft Filter

namespace Bec.Soft

open Challenge (Torus)
open ChallengeLimit (green)
open Cone

/-! ### Coordinate monotonicity -/

theorem monotonicity : ChallengeLemmas.monotonicity := by
  intro d L t U μ β ht hU hβ i r
  have g (s : Torus d L) := green_tendsto (d := d) (L := L) (μ := μ) (β := β) ht hU s
  have h := (Bf_pos hβ).mono fun b hb =>
    shape (d := d) (L := L) (hc := hcf U) (μ := μ) ht (ue_pos hU) hb
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (g _) (g r) (h.mono fun b hb => hb.even i r),
    fun j k hjk hk => le_of_tendsto_of_tendsto (g _) (g _) (h.mono fun b hb => hb.anti i r j k hjk hk)⟩

/-! ### The product inequality -/

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

theorem word_number (x y u : X) : (fun p q : Config hard => hop x y p q * (q.1 u : ℂ)) =
    word hard (rai hard x * low hard y * nu hard u) := by
  funext p q
  rw [word, ent_mul, Finset.sum_eq_single q.1]
  · rw [ent_nu_ok q.2, if_pos rfl, hop_eq]
  · intro r _ hr
    rw [ent_nu_ok q.2, if_neg hr, mul_zero]
  · intro hn
    have : ent (nu hard u) q.1 q.1 = 0 := Finsupp.notMem_support_iff.mp hn
    rw [this, mul_zero]

theorem number_hasSum (h : Sys w U β) (x y u : X) :
    HasSum (fun N => (trace (heat (hard := hard) (ham w U v (fun _ _ => 0) 0) β N *
      block (fun p q => hop x y p q * (q.1 u : ℂ)) N)).re)
      (ev hard w U v β (rai hard x * low hard y * nu hard u)).re := by
  refine (Complex.hasSum_re (ev_hasSum (hard := hard) (v := v) h
    ((EntB.rl x y).hop u u))).congr_fun fun N => ?_
  rw [word_number, heat_zero]
  rfl

theorem corrNumber_eq (h : Sys w U β) (x y u : X) :
    ChallengeLemmas.corrNumber hard w U v β x y u = corr3 hard w U v β x y u := by
  rw [ChallengeLemmas.corrNumber, (number_hasSum h x y u).tsum_eq]
  rfl

theorem SdS_hard {u : X} (hu : hard u = true) : Sd hard u * S hard u = ten 1 (nu hard u) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hard_facts hu
  have hn : nu hard u * nu hard u = nu hard u := by
    conv_lhs => rw [nu, mul_assoc]
    change rai hard u * (low hard u * nu hard u) = _
    rw [h₃]
    rfl
  have e₁ : (1 - nu hard u) * (1 - nu hard u) = 1 - nu hard u := by
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hn, sub_self, sub_zero]
  have e₂ : rai hard u * low hard u = nu hard u := rfl
  rw [Sd, S, A1, B0, if_pos hu, if_pos hu, if_pos hu, add_mul, mul_add, mul_add, ten_mul, ten_mul,
    ten_mul, ten_mul, e₁, e₂, h₆, h₄, hn, ten_zero_right, ten_zero_right, add_zero, zero_add,
    ← ten_add_left, sub_add_cancel]

/-- The folded hole operator at a hard-core site has nonnegative entries. -/
theorem hole_nn {u : X} (hu : hard u = true) (M : ℕ) :
    Nn (cj hard M (mat hard M M (1 + E2 hard u u))) := by
  have e : cj hard M (mat hard M M (1 + E2 hard u u)) =
      mat hard M M (ten 1 (1 - nu hard u) + Cd hard u * C hard u) := by
    have h₁ : cj hard M (mat hard M M (1 : Op2 X)) = mat hard M M 1 := by
      rw [mat_one, map_one]
    rw [mat_add, map_add, cj_E2, h₁, ← mat_add, SdS_hard hu, ten_sub_right, ten_one]
    congr 1
    abel
  rw [e]
  exact mat_nn ((Pos.one.ten (Pos.one_sub hu)).add ((Cd_pos u).mul (C_pos u))) M

theorem hole_nonneg (h : Sys w U β) (x y : X) {u : X} (hu : hard u = true) (M : ℕ) :
    0 ≤ trace (e2 w U v β hard M *
      mat hard M M ((K2 hard x y - E2 hard x y) * (1 + E2 hard u u))) := by
  refine folded_trace_nonneg h ?_
  have hs : Sh hard (1 + E2 hard u u) 0 0 := by
    have := (Sh1.one (hard := hard)).ten Sh1.one
    rw [ten_one] at this
    exact this.add (E2_sh u u)
  rw [← mat_mul _ hs (M := M) (by omega), map_mul, cj_minus, Matrix.smul_mul]
  exact Nn.smul ((mat_nn ((Sd_pos x).mul (S_pos y)) M).mul (hole_nn hu M)) (by norm_num)

theorem hole_has (h : Sys w U β) (x y u : X) :
    Has2 hard w U v β ((K2 hard x y - E2 hard x y) * (1 + E2 hard u u))
      (2 * (ev hard w U v β (rai hard x * low hard y) * ev hard w U v β 1 -
        ev hard w U v β (rai hard x * low hard u) * ev hard w U v β (low hard y * rai hard u))) := by
  have b₁ := EntB.rai (hard := hard) x
  have b₂ := EntB.low (hard := hard) y
  have b₃ := EntB.rl (hard := hard) x y
  have b₅ := EntB.one (X := X)
  have r₁ := Sh1.rai (hard := hard) x
  have r₂ := Sh1.low (hard := hard) y
  have e : (K2 hard x y - E2 hard x y) * (1 + E2 hard u u) =
      ((ten (rai hard x * low hard y) 1 + ten 1 (rai hard x * low hard y)) +
        ((ten (rai hard x * low hard y * rai hard u) (low hard u) +
          ten (rai hard x * low hard y * low hard u) (rai hard u)) +
        (ten (rai hard u) (rai hard x * low hard y * low hard u) +
          ten (low hard u) (rai hard x * low hard y * rai hard u)))) -
      ((ten (rai hard x) (low hard y) + ten (low hard y) (rai hard x)) +
        ((ten (rai hard x * rai hard u) (low hard y * low hard u) +
          ten (rai hard x * low hard u) (low hard y * rai hard u)) +
        (ten (low hard y * rai hard u) (rai hard x * low hard u) +
          ten (low hard y * low hard u) (rai hard x * rai hard u)))) := by
    rw [K2, E2, E2]
    simp only [mul_add, add_mul, sub_mul, ten_mul, one_mul, mul_one]
    abel
  rw [e]
  have P {S T : Op1 X} (hS : EntB S) (hT : EntB T) : Has2 hard w U v β (ten S T) _ :=
    Has2.ten h hS hT
  have ru {S : Op1 X} (hS : EntB S) : EntB (S * rai hard u) := hS.mul_rai u
  have lu {S : Op1 X} (hS : EntB S) : EntB (S * low hard u) := hS.mul_low u
  have c₁ := EntB.rai (hard := hard) u
  have c₂ := EntB.low (hard := hard) u
  have hs := (((P b₃ b₅).add (P b₅ b₃)).add (((P (ru b₃) c₂).add (P (lu b₃) c₁)).add
      ((P c₁ (lu b₃)).add (P c₂ (ru b₃))))).sub
      (((P b₁ b₂).add (P b₂ b₁)).add (((P (ru b₁) (lu b₂)).add (P (lu b₁) (ru b₂))).add
      ((P (ru b₂) (lu b₁)).add (P (lu b₂) (ru b₁)))))
  refine (congrArg (Has2 hard w U v β _) ?_).mp hs
  have z₁ : ev hard w U v β (low hard u) = 0 := ev_shift (Sh1.low u) (by omega)
  have z₂ : ev hard w U v β (rai hard u) = 0 := ev_shift (Sh1.rai u) (by omega)
  have z₃ : ev hard w U v β (low hard y) = 0 := ev_shift r₂ (by omega)
  have z₄ : ev hard w U v β (rai hard x) = 0 := ev_shift r₁ (by omega)
  have z₅ : ev hard w U v β (low hard y * low hard u) = 0 :=
    ev_shift (r₂.mul (Sh1.low u)) (by omega)
  rw [z₁, z₂, z₃, z₄, z₅]
  ring

/-- The product inequality at a hard-core site. -/
theorem corr_product_hard (h : Sys w U β) {x y u : X} (hy : y ≠ u) (hu : hard u = true) :
    corr hard w U v β x u * corr hard w U v β u y ≤ corr hard w U v β x y := by
  have hz := Zp_pos (hard := hard) (v := v) h
  have hs := (Complex.hasSum_re (hole_has (hard := hard) (v := v) h x y u)).nonneg fun M =>
    (Complex.le_def.mp (hole_nonneg (hard := hard) h x y hu M)).1
  rw [low_rai hard hy, ev_rl h x y, ev_rl h x u, ev_rl h u y, ev_one h] at hs
  have e : (2 * (((Zp hard w U v β * corr hard w U v β x y : ℝ) : ℂ) * (Zp hard w U v β : ℂ) -
      ((Zp hard w U v β * corr hard w U v β x u : ℝ) : ℂ) *
        ((Zp hard w U v β * corr hard w U v β u y : ℝ) : ℂ))).re =
      2 * Zp hard w U v β ^ 2 * (corr hard w U v β x y -
        corr hard w U v β x u * corr hard w U v β u y) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, zero_mul]
    ring
  rw [e] at hs
  have := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * Zp hard w U v β ^ 2)).mp hs
  linarith

theorem product : ChallengeLemmas.product := by
  intro X _ _ hard w U v β hβ hU hw hs hd x y u _ _ hy
  have h : Sys w U β := ⟨hβ, hU, hw, hs, hd⟩
  refine ⟨(number_hasSum h x y u).summable, ?_, fun hu => corr_product_hard h hy hu⟩
  rw [corrNumber_eq h]
  exact corr_product h hy

end Bec.Soft

#check (Bec.Soft.monotonicity : ChallengeLemmas.monotonicity)
#check (Bec.Soft.product : ChallengeLemmas.product)
#print axioms Bec.Soft.monotonicity
#print axioms Bec.Soft.product
