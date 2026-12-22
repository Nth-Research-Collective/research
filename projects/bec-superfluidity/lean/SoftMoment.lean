import SoftSpread

/-! One-copy bounds for a number operator times a bond. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

variable (hard w U v β) in
/-- The real part of a normalized one-copy expectation. -/
def xp (S : Op1 X) : ℝ := (ev hard w U v β S).re / Zp hard w U v β

theorem xp_add (h : Sys w U β) {S T : Op1 X} (hS : EntB S) (hT : EntB T) :
    xp hard w U v β (S + T) = xp hard w U v β S + xp hard w U v β T := by
  rw [xp, ev_add h hS hT, Complex.add_re, add_div]; rfl
theorem xp_smul (h : Sys w U β) {S : Op1 X} (hS : EntB S) (r : ℝ) :
    xp hard w U v β ((r : ℂ) • S) = r * xp hard w U v β S := by
  rw [xp, ev_smul h hS, Complex.re_ofReal_mul, mul_div_assoc]; rfl
theorem xp_rl (h : Sys w U β) (x y : X) :
    xp hard w U v β (rai hard x * low hard y) = corr hard w U v β x y := by
  rw [xp, ev_rl h, Complex.ofReal_re, mul_div_cancel_left₀ _ (Zp_pos h).ne']

/-- `⟨T† T⟩ ≥ 0` for a word that lowers the number by `k`. -/
theorem xp_psd (h : Sys w U β) {S T : Op1 X} {k : ℕ} (hT : Sh1 hard T k 0)
    (ha : ∀ p q, ent S p q = star (ent T q p)) (hb : EntB (S * T)) :
    0 ≤ xp hard w U v β (S * T) := by
  refine div_nonneg ((Complex.hasSum_re (ev_hasSum (v := v) h hb)).nonneg fun N => ?_) (Zp_pos h).le
  rw [blk_word]
  by_cases hN : k ≤ N
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hp := trace_exp_psd (T0_herm (hard := hard) (v := v) h (K + k)) (blk hard K (K + k) T)
    rw [blk_star ha, blk_mul S hT (by omega)] at hp
    exact hp
  · have : blk hard N N (S * T) = 0 := by
      ext p q
      by_contra hne
      obtain ⟨r, _, h₂⟩ := exists_mid hne
      have h₃ := (hT r q.1.1 q.1.2 h₂).2
      have : num q.1.1 = N := q.2
      omega
    rw [this, Matrix.mul_zero, trace_zero, Complex.zero_re]

/-- The adjoint of a product. -/
theorem adj_mul {A : Type} [DecidableEq A] {B B' D D' : Op A} (h₁ : ∀ p q, ent B' p q = star (ent B q p))
    (h₂ : ∀ p q, ent D' p q = star (ent D q p)) (p q : A) :
    ent (D' * B') p q = star (ent (B * D) q p) := by
  rw [ent_mul, ent_mul, star_sum]
  let f : A → ℂ := fun r => ent D' p r * ent B' r q
  have e₁ : ∑ r ∈ (act B' q).support, f r = ∑ r ∈ (act B' q).support ∪ (act D p).support, f r :=
    Finset.sum_subset Finset.subset_union_left fun r _ hr => by
      have : ent B' r q = 0 := Finsupp.notMem_support_iff.mp hr
      simp [f, this]
  have e₂ : ∑ r ∈ (act D p).support, f r = ∑ r ∈ (act B' q).support ∪ (act D p).support, f r :=
    Finset.sum_subset Finset.subset_union_right fun r _ hr => by
      have : ent D r p = 0 := Finsupp.notMem_support_iff.mp hr
      simp [f, h₂, this]
  refine (e₁.trans e₂.symm).trans (Finset.sum_congr rfl fun r _ => ?_)
  rw [star_mul', ← h₁, ← h₂, mul_comm]

/-! ### Reordering -/

omit [Fintype X] in
theorem nu_rai_self (u : X) : nu hard u * rai hard u = rai hard u * nu hard u + rai hard u := by
  cases hu : hard u
  · rw [nu, mul_assoc, ccr hard hu, mul_add, mul_one]
  · obtain ⟨_, _, _, _, h₅, h₆⟩ := hard_facts hu
    rw [h₅, h₆, zero_add]
omit [Fintype X] in
theorem low_nu_self (u : X) : low hard u * nu hard u = nu hard u * low hard u + low hard u := by
  cases hu : hard u
  · rw [nu, ← mul_assoc, ccr hard hu, add_mul, one_mul]
  · obtain ⟨_, _, h₃, h₄, _, _⟩ := hard_facts hu
    rw [h₃, h₄, zero_add]

omit [Fintype X] in
theorem nu_rai (u x : X) : nu hard u * rai hard x =
    rai hard x * nu hard u + ((if u = x then 1 else 0 : ℝ) : ℂ) • rai hard x := by
  by_cases e : u = x
  · subst e
    simp [nu_rai_self]
  · rw [if_neg e, Complex.ofReal_zero, zero_smul, add_zero]
    exact comm_nu_rai e
omit [Fintype X] in
theorem low_nu (u y : X) : low hard y * nu hard u =
    nu hard u * low hard y + ((if u = y then 1 else 0 : ℝ) : ℂ) • low hard y := by
  by_cases e : u = y
  · subst e
    simp [low_nu_self]
  · rw [if_neg e, Complex.ofReal_zero, zero_smul, add_zero]
    exact (comm_nu_low e).symm

variable (hard) in
/-- `b_x† n_u b_y`. -/
def wd (u x y : X) : Op1 X := rai hard x * (nu hard u * low hard y)

theorem wd_EB (u x y : X) : EntB (wd hard u x y) := by
  rw [wd, ← mul_assoc]
  exact (((EntB.rai x).hop u u)).mul_low y

omit [Fintype X] in
theorem nu_bond (u x y : X) : nu hard u * (rai hard x * low hard y) =
    wd hard u x y + ((if u = x then 1 else 0 : ℝ) : ℂ) • (rai hard x * low hard y) := by
  rw [← mul_assoc, nu_rai, add_mul, smul_mul_assoc, mul_assoc]; rfl
omit [Fintype X] in
theorem bond_nu (u x y : X) : rai hard x * low hard y * nu hard u =
    wd hard u x y + ((if u = y then 1 else 0 : ℝ) : ℂ) • (rai hard x * low hard y) := by
  rw [mul_assoc, low_nu, mul_add, mul_smul_comm]; rfl

theorem wd_le (h : Sys w U β) (u x y : X) :
    xp hard w U v β (wd hard u x y) + xp hard w U v β (wd hard u y x) ≤
      xp hard w U v β (wd hard u x x) + xp hard w U v β (wd hard u y y) := by
  have hT : Sh1 hard (low hard u * (low hard x - low hard y)) 2 0 :=
    (Sh1.low u).mul ((Sh1.low x).sub (Sh1.low y))
  have e : ((rai hard x - rai hard y) * rai hard u) * (low hard u * (low hard x - low hard y)) =
      (wd hard u x x + wd hard u y y) + ((-1 : ℝ) : ℂ) • (wd hard u x y + wd hard u y x) := by
    simp only [wd, nu, mul_sub, sub_mul, mul_assoc]
    push_cast
    rw [neg_one_smul]
    abel
  have b (x y : X) : EntB (wd hard u x y) := wd_EB u x y
  have hb := ((b x x).add (b y y)).add (((b x y).add (b y x)).smul ((-1 : ℝ) : ℂ))
  have hs (p q : Occ X) : ent (rai hard x - rai hard y) p q = star (ent (low hard x - low hard y) q p) := by
    rw [ent_sub, ent_sub, star_sub, star_rai, star_rai]
  have := xp_psd (hard := hard) (v := v) h hT (S := (rai hard x - rai hard y) * rai hard u)
    (adj_mul (star_rai u) hs) (by rw [e]; exact hb)
  rw [e, xp_add h ((b x x).add (b y y)) (((b x y).add (b y x)).smul _),
    xp_smul h ((b x y).add (b y x)), xp_add h (b x x) (b y y), xp_add h (b x y) (b y x)] at this
  linarith

theorem wd_self (h : Sys w U β) (u x : X) : xp hard w U v β (wd hard u x x) ≤
    xp hard w U v β (nu hard u * nu hard x) := by
  have b := wd_EB (hard := hard) u x x
  have c := EntB.rl (hard := hard) x x
  have e : nu hard u * nu hard x = _ := nu_bond (hard := hard) u x x
  rw [e, xp_add h b (c.smul _), xp_smul h c, xp_rl h]
  have := corr_nonneg (hard := hard) (v := v) h x x
  split_ifs <;> linarith

omit [Fintype X] in
theorem nu_comm (u x : X) : nu hard u * nu hard x = nu hard x * nu hard u := by
  by_cases e : u = x
  · rw [e]
  · exact ((comm_nu_rai e).mul_right (comm_nu_low e)).eq

theorem nu_nu_le (h : Sys w U β) (u x : X) : 2 * xp hard w U v β (nu hard u * nu hard x) ≤
    xp hard w U v β (nu hard u * nu hard u) + xp hard w U v β (nu hard x * nu hard x) := by
  have b (u x : X) : EntB (nu hard u * nu hard x) := (EntB.nu u).hop x x
  have e : (nu hard u - nu hard x) * (nu hard u - nu hard x) =
      (nu hard u * nu hard u + nu hard x * nu hard x) + ((-2 : ℝ) : ℂ) • (nu hard u * nu hard x) := by
    rw [mul_sub, sub_mul, sub_mul, nu_comm x u]
    push_cast
    module
  have hb := ((b u u).add (b x x)).add ((b u x).smul ((-2 : ℝ) : ℂ))
  have := xp_psd (hard := hard) (v := v) h (S := nu hard u - nu hard x)
    ((Sh1.nu' u).sub (Sh1.nu' x)) (fun p q => by rw [ent_sub, ent_sub, star_sub, ← star_nu, ← star_nu])
    (by rw [e]; exact hb)
  rw [e, xp_add h ((b u u).add (b x x)) ((b u x).smul _), xp_smul h (b u x),
    xp_add h (b u u) (b x x)] at this
  linarith

/-- The symmetrized product of a number operator and a bond. -/
theorem half_bond_le (h : Sys w U β) {x y : X} (hxy : x ≠ y) (u : X) {m ρ : ℝ}
    (hm : ∀ z, xp hard w U v β (nu hard z * nu hard z) ≤ m) (hρ : corr hard w U v β x y ≤ ρ) :
    (xp hard w U v β (nu hard u * (rai hard x * low hard y)) +
      xp hard w U v β (rai hard x * low hard y * nu hard u)) +
    (xp hard w U v β (nu hard u * (rai hard y * low hard x)) +
      xp hard w U v β (rai hard y * low hard x * nu hard u)) ≤ 2 * (2 * m + ρ) := by
  have b₁ := wd_EB (hard := hard) u x y
  have b₂ := wd_EB (hard := hard) u y x
  have c₁ := EntB.rl (hard := hard) x y
  have c₂ := EntB.rl (hard := hard) y x
  rw [nu_bond, bond_nu, nu_bond, bond_nu, xp_add h b₁ (c₁.smul _), xp_add h b₁ (c₁.smul _),
    xp_add h b₂ (c₂.smul _), xp_add h b₂ (c₂.smul _), xp_smul h c₁, xp_smul h c₁, xp_smul h c₂,
    xp_smul h c₂, xp_rl h, xp_rl h, corr_symm h y x]
  have h₁ := wd_le (hard := hard) (v := v) h u x y
  have h₂ := wd_self (hard := hard) (v := v) h u x
  have h₃ := wd_self (hard := hard) (v := v) h u y
  have h₄ := nu_nu_le (hard := hard) (v := v) h u x
  have h₅ := nu_nu_le (hard := hard) (v := v) h u y
  have h₆ := corr_nonneg (hard := hard) (v := v) h x y
  have := hm u
  have := hm x
  have := hm y
  by_cases e₁ : u = x
  · have e₂ : u ≠ y := fun e => hxy (e₁.symm.trans e)
    rw [if_pos e₁, if_neg e₂]
    linarith
  · by_cases e₂ : u = y
    · rw [if_neg e₁, if_pos e₂]
      linarith
    · rw [if_neg e₁, if_neg e₂]
      linarith

/-! ### Two copies -/

theorem half_K2 (h : Sys w U β) (u x y : X) :
    av w U v β (fun M => (1 / 2 : ℂ) • antiComm (mat hard M M (K2 hard u u)) (mat hard M M (K2 hard x y))) =
      xp hard w U v β (nu hard u * (rai hard x * low hard y)) +
        xp hard w U v β (rai hard x * low hard y * nu hard u) +
        2 * (corr hard w U v β u u * corr hard w U v β x y) := by
  have b₁ := EntB.nu (hard := hard) u
  have b₂ := EntB.rl (hard := hard) x y
  have b₃ : EntB (nu hard u * (rai hard x * low hard y)) := b₁.hop x y
  have b₄ : EntB (rai hard x * low hard y * nu hard u) := b₂.hop u u
  have o := EntB.one (X := X)
  have e₀ : K2 hard u u * K2 hard x y + K2 hard x y * K2 hard u u =
      ((ten (nu hard u * (rai hard x * low hard y)) 1 +
        ten 1 (nu hard u * (rai hard x * low hard y)) +
        (ten (nu hard u) (rai hard x * low hard y) + ten (rai hard x * low hard y) (nu hard u))) +
      (ten (rai hard x * low hard y * nu hard u) 1 + ten 1 (rai hard x * low hard y * nu hard u) +
        (ten (nu hard u) (rai hard x * low hard y) + ten (rai hard x * low hard y) (nu hard u)))) := by
    have hK : K2 hard u u = ten (nu hard u) 1 + ten 1 (nu hard u) := rfl
    rw [hK, K2]
    simp only [mul_add, add_mul, ten_mul, one_mul, mul_one]
    abel
  have e := congrArg (fun T : Op2 X => (1 / 2 : ℂ) • T) e₀
  have P {S T : Op1 X} (hS : EntB S) (hT : EntB T) : Has2 hard w U v β (ten S T) _ :=
    Has2.ten h hS hT
  have hs := (((((P b₃ o).add (P o b₃)).add ((P b₁ b₂).add (P b₂ b₁))).add
    (((P b₄ o).add (P o b₄)).add ((P b₁ b₂).add (P b₂ b₁)))).smul (1 / 2 : ℂ))
  rw [← e] at hs
  have hm : (fun M => (1 / 2 : ℂ) • antiComm (mat hard M M (K2 hard u u)) (mat hard M M (K2 hard x y))) =
      fun M => mat hard M M ((1 / 2 : ℂ) • (K2 hard u u * K2 hard x y + K2 hard x y * K2 hard u u)) := by
    funext M
    rw [mat_smul, mat_add, ← mat_mul _ (K2_sh x y) (M := M) (by omega),
      ← mat_mul _ (K2_sh u u) (M := M) (by omega)]
    rfl
  rw [hm, Has2.av h hs]
  have hz := (Zp_pos (hard := hard) (v := v) h).ne'
  have hn : ev hard w U v β (nu hard u) = _ := ev_rl h u u
  rw [ev_one h, hn, ev_rl h, xp, xp]
  set A := ev hard w U v β (nu hard u * (rai hard x * low hard y))
  set B := ev hard w U v β (rai hard x * low hard y * nu hard u)
  set Z := Zp hard w U v β
  have e₂ : (1 / 2 : ℂ) * (A * (Z : ℂ) + (Z : ℂ) * A +
      (((Z * corr hard w U v β u u : ℝ) : ℂ) * ((Z * corr hard w U v β x y : ℝ) : ℂ) +
        ((Z * corr hard w U v β x y : ℝ) : ℂ) * ((Z * corr hard w U v β u u : ℝ) : ℂ)) +
      (B * (Z : ℂ) + (Z : ℂ) * B +
      (((Z * corr hard w U v β u u : ℝ) : ℂ) * ((Z * corr hard w U v β x y : ℝ) : ℂ) +
        ((Z * corr hard w U v β x y : ℝ) : ℂ) * ((Z * corr hard w U v β u u : ℝ) : ℂ)))) =
      (Z : ℂ) * (A + B) + ((2 * Z ^ 2 * (corr hard w U v β u u * corr hard w U v β x y) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e₂, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.add_re]
  field_simp

/-- The number on a small set times a bond. -/
theorem half_set_le (h : Sys w U β) {x y : X} (hxy : x ≠ y) {m ρ : ℝ}
    (hm : ∀ z, xp hard w U v β (nu hard z * nu hard z) ≤ m)
    (hρ : ∀ x y, corr hard w U v β x y ≤ ρ) {c : X → ℝ} (hc : ∀ u, 0 ≤ c u) :
    av w U v β (fun M => (1 / 2 : ℂ) • antiComm (Ym hard c M) (bd hard x y M)) ≤
      (∑ u, c u) * (2 * (2 * m + ρ) + 4 * ρ ^ 2) := by
  have tA (u x y : X) : Tame hard fun M => (1 / 2 : ℂ) • antiComm (mat hard M M (K2 hard u u))
      (mat hard M M (K2 hard x y)) := ((Tame.K2 u u).anti (Tame.K2 x y)).smul _
  have e : (fun M => (1 / 2 : ℂ) • antiComm (Ym hard c M) (bd hard x y M)) = fun M => ∑ u, (c u : ℂ) •
      ((1 / 2 : ℂ) • antiComm (mat hard M M (K2 hard u u)) (mat hard M M (K2 hard x y)) +
        (1 / 2 : ℂ) • antiComm (mat hard M M (K2 hard u u)) (mat hard M M (K2 hard y x))) := by
    funext M
    unfold bd Ym antiComm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← smul_add, smul_comm (c u : ℂ), Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    congr 2
    noncomm_ring
  rw [e, av_sum h _ fun u _ => ((tA u x y).add (tA u y x)).smul _, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [av_smul h ((tA u x y).add (tA u y x)), av_add h (tA u x y) (tA u y x), half_K2 h, half_K2 h]
  refine mul_le_mul_of_nonneg_left ?_ (hc u)
  have h₁ := half_bond_le (hard := hard) (v := v) h hxy u hm (hρ x y)
  have h₂ := corr_nonneg (hard := hard) (v := v) h u u
  have h₃ := corr_nonneg (hard := hard) (v := v) h x y
  have h₄ : corr hard w U v β u u * corr hard w U v β x y ≤ ρ ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (hρ u u) (hρ x y) h₃ (h₂.trans (hρ u u))
  rw [corr_symm h y x]
  linarith

end Bec.Soft

#print axioms Bec.Soft.half_set_le
