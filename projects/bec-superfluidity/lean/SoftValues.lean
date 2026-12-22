import SoftCorr

/-! Values and positivity of the partition trace and the correlations. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone SecondVar Pairing

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {a : X → X → ℝ} {β : ℝ}

/-! ### Sign structure in one copy -/

theorem hop_nonneg (x y : X) (p q : Config hard) : 0 ≤ hop x y p q := by
  rw [hop_eq]
  exact (Pos.rai x).mul (Pos.low y) p.1 q.1

theorem T0_metzler (h : Sys w U β) (N : ℕ) : Metzler (block (hard := hard) (T0 w U v β) N) := by
  have e : block (hard := hard) (T0 w U v β) N = (∑ x, ∑ y, ((β * w x y : ℝ) : ℂ) • block (hop x y) N) +
      diagonal fun p => ((-β * energy U v p.1 : ℝ) : ℂ) := by
    ext p q
    rw [block, T0, ham_zero, Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply, mul_add,
      neg_mul_neg, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_apply, block, smul_eq_mul]
      push_cast
      ring
    · by_cases hpq : p = q
      · simp [hpq]
      · have : p.1 ≠ q.1 := fun e => hpq (Subtype.ext e)
        simp [hpq, this]
  rw [e]
  refine Metzler.add (Metzler.sum _ fun x _ => Metzler.sum _ fun y _ => Metzler.smul ?_
    (mul_nonneg h.hb.le (h.hw x y))) (Metzler.diagonal _)
  exact Nn.metzler fun p q => hop_nonneg x y p.1 q.1

theorem eK_nn (h : Sys w U β) (N : ℕ) : Nn (eK w U v β hard N) := (T0_metzler h N).exp

/-- A nonnegative kernel has a real nonnegative total. -/
theorem tt_real (h : Sys w U β) {S : Config hard → Config hard → ℂ} (hS : Mild S)
    (hp : ∀ p q, 0 ≤ S p q) : tt w U v β S =
      ((∑' N, (trace (eK w U v β hard N * block S N)).re : ℝ) : ℂ) ∧
    (∀ N, 0 ≤ (trace (eK w U v β hard N * block S N)).re) ∧
    Summable fun N => (trace (eK w U v β hard N * block S N)).re := by
  have hs := tt_hasSum (v := v) h hS
  have hn (N : ℕ) : 0 ≤ trace (eK w U v β hard N * block S N) :=
    ((eK_nn h N).mul fun p q => hp p.1 q.1).trace
  have hr := Complex.hasSum_re hs
  have hi := Complex.hasSum_im hs
  refine ⟨Complex.ext ?_ ?_, fun N => (Complex.le_def.mp (hn N)).1, hr.summable⟩
  · rw [Complex.ofReal_re, hr.tsum_eq]
  · rw [Complex.ofReal_im]
    exact hi.unique (hasSum_zero.congr_fun fun N => (Complex.le_def.mp (hn N)).2.symm)

/-! ### The partition trace -/

theorem G1_herm (h : Sys w U β) (ha : IsAntisymm a) (s : ℝ) (N : ℕ) :
    (G1 w U v a β hard s N).IsHermitian := by
  rw [G1_eq]
  ext p q
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, block, block, ham, ham,
    smul_eq_mul, smul_eq_mul, star_mul', star_add]
  simp only [star_neg, star_sum]
  congr 1
  · simp
  · congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hr : star (hop y x q.1 p.1) = hop x y p.1 q.1 := by
        rw [hop_symm]
        have := hop_nonneg x y p.1 q.1
        exact Complex.conj_eq_iff_im.mpr (Complex.le_def.mp this).2.symm
      rw [star_mul', star_mul', hr, h.hs y x, ha x y]
      congr 1
      congr 1
      · exact Complex.conj_ofReal _
      · change (starRingEnd ℂ) _ = _
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 1
        push_cast
        ring
    · by_cases e : p.1 = q.1
      · rw [if_pos e, if_pos e.symm, e]
        exact Complex.conj_ofReal _
      · rw [if_neg e, if_neg (Ne.symm e), star_zero]

theorem ZN_nonneg (h : Sys w U β) (ha : IsAntisymm a) (s : ℝ) (N : ℕ) :
    0 ≤ ZN w U v a β hard s N := by
  have := Bec.Corr.trace_exp_mul_star_nonneg (G1_herm (hard := hard) (v := v) h ha s N) 1
  simpa [ZN] using this

def vac (hard : X → Bool) : Sector hard 0 := ⟨⟨fun _ => 0, fun _ _ => Nat.zero_le _⟩, by simp [number]⟩

theorem sector_zero (p q : Sector hard 0) : p = q := by
  have h (r : Sector hard 0) (x : X) : r.1.1 x = 0 :=
    Nat.le_zero.mp ((le_number r.1 x).trans r.2.le)
  exact Subtype.ext (Subtype.ext (funext fun x => by rw [h, h]))

theorem ZN_zero_pos (h : Sys w U β) (s : ℝ) : 0 < ZN w U v a β hard s 0 := by
  have e : G1 w U v a β hard s 0 = diagonal fun p => ((-β * energy U v p.1 : ℝ) : ℂ) := by
    ext p q
    rw [sector_zero p q, G1_diag w U v a β h.hd, Matrix.diagonal_apply_eq]
  rw [ZN, e, Matrix.exp_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_pos (fun p _ => ?_) ⟨vac hard, Finset.mem_univ _⟩
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_ofReal_re]
  exact Real.exp_pos _

theorem partition_pos (h : Sys w U β) (ha : IsAntisymm a) (s : ℝ) :
    0 < partition hard w U v a β s := by
  rw [partition_eq]
  exact (ZN_summable h s).tsum_pos (ZN_nonneg h ha s) 0 (ZN_zero_pos h s)

variable (hard w U v β) in
/-- The partition value at zero phase. -/
def Zp : ℝ := partition hard w U v (fun _ _ => 0) β 0

theorem Zp_eq (a : X → X → ℝ) : partition hard w U v a β 0 = Zp hard w U v β := by
  unfold Zp partition heat block
  simp only [ham_phase_zero w U v a]

theorem Zp_pos (h : Sys w U β) : 0 < Zp hard w U v β :=
  partition_pos h (fun _ _ => by simp) 0

theorem tt_del (h : Sys w U β) :
    tt w U v β (del : Config hard → Config hard → ℂ) = (Zp hard w U v β : ℂ) := by
  rw [(tt_real h mild_del fun p q => by unfold del; split_ifs <;> simp).1]
  congr 1
  refine tsum_congr fun N => ?_
  rw [block_del, Matrix.mul_one]
  rfl

theorem tt_hop (h : Sys w U β) (x y : X) : tt w U v β (hop (hard := hard) x y) =
    ((Zp hard w U v β * corr hard w U v β x y : ℝ) : ℂ) := by
  rw [(tt_real h (mild_hop x y) (hop_nonneg x y)).1, corr, ← Zp, mul_div_cancel₀ _ (Zp_pos h).ne']
  rfl

theorem corr_symm (h : Sys w U β) (x y : X) :
    corr hard w U v β x y = corr hard w U v β y x := by
  have e := tt_hop_symm (hard := hard) (v := v) h x y
  rw [tt_hop h, tt_hop h] at e
  exact mul_left_cancel₀ (Zp_pos h).ne' (Complex.ofReal_injective e)

theorem corr_nonneg (h : Sys w U β) (x y : X) : 0 ≤ corr hard w U v β x y :=
  div_nonneg (tsum_nonneg fun N => (tt_real (v := v) h (mild_hop x y) (hop_nonneg x y)).2.1 N)
    (Zp_pos h).le

/-! ### Normal ordering -/

omit [Fintype X] in
theorem word_add (S T : Op1 X) :
    word hard (S + T) = fun p q => word hard S p q + word hard T p q := rfl

theorem swap_word (x u : X) : word hard (low hard u * rai hard x) =
    if x = u then (if hard x = true then fun p q => del p q + (-1) * hop x x p q
      else fun p q => hop x x p q + del p q) else hop x u := by
  split_ifs with h₁ h₂
  · subst h₁
    rw [car hard h₂]
    funext p q
    rw [del_eq, hop_word, word, word, word, ent_sub]
    ring
  · subst h₁
    rw [ccr hard (by simpa using h₂)]
    funext p q
    rw [del_eq, hop_word]
    rfl
  · rw [hop_word, low_rai hard (Ne.symm h₁)]

theorem symm_total (h : Sys w U β) (x u : X) :
    tt w U v β (hop (hard := hard) x u) + tt w U v β (word hard (low hard u * rai hard x)) =
      ((2 * Zp hard w U v β * symmCorr hard w U v β x u : ℝ) : ℂ) := by
  have hz := Zp_pos (hard := hard) (v := v) h
  rw [swap_word, symmCorr]
  split_ifs with h₁ h₂
  · subst h₁
    rw [tt_add h mild_del ((mild_hop x x).smul (-1)), tt_del h]
    have : tt w U v β (fun p q : Config hard => (-1 : ℂ) * hop x x p q) =
        -tt w U v β (hop (hard := hard) x x) := by
      refine (tt_hasSum h ((mild_hop x x).smul (-1))).unique
        ((tt_hasSum h (mild_hop x x)).neg.congr_fun fun N => ?_)
      rw [← trace_neg, ← Matrix.mul_neg]
      congr 2
      ext p q
      simp [block]
    rw [this]
    push_cast
    ring
  · subst h₁
    rw [tt_add h (mild_hop x x) mild_del, tt_del h, tt_hop h]
    push_cast
    ring
  · rw [tt_hop h]
    push_cast
    ring

theorem kt_swap (h : Sys w U β) (ha : IsAntisymm a) (x u : X) :
    kt w U v a β (word hard (low hard u * rai hard x)) = kt w U v a β (hop (hard := hard) x u) := by
  rw [swap_word]
  have h₀ (x : X) : kt w U v a β (hop (hard := hard) x x) = 0 :=
    self_eq_neg.mp (kt_hop_anti h ha x x)
  split_ifs with h₁ h₂
  · subst h₁
    have : kt w U v a β (fun p q : Config hard => (-1 : ℂ) * hop x x p q) =
        -kt w U v a β (hop (hard := hard) x x) := by
      refine (kt_hasSum h ((mild_hop x x).smul (-1))).unique
        ((kt_hasSum h (mild_hop x x)).neg.congr_fun fun N => ?_)
      have e : block (hard := hard) (fun p q => (-1 : ℂ) * hop x x p q) N =
          (-1 : ℂ) • block (hop x x) N := rfl
      rw [e, pair_smul_right, neg_one_mul]
    rw [kt_add h mild_del ((mild_hop x x).smul (-1)), kt_del h ha, this, h₀, neg_zero, add_zero]
  · subst h₁
    rw [kt_add h (mild_hop x x) mild_del, kt_del h ha, add_zero]
  · rfl

/-! ### Strict positivity of the correlations -/

/-- One particle at `x`. -/
def one1 (hard : X → Bool) (x : X) : Sector hard 1 :=
  ⟨⟨Pi.single x 1, fun y _ => by
    by_cases e : y = x
    · subst e; simp
    · simp [e]⟩, by simp [number]⟩

theorem hop_one1 (x y : X) : hop x y (one1 hard x).1 (one1 hard y).1 = 1 := by
  rw [hop_eq, ent_mul_low, ent_rai, low, ent_loc]
  have e₁ : Function.update ((one1 hard y).1.1) y ((one1 hard y).1.1 y - 1) = 0 := by
    funext z
    by_cases hz : z = y
    · subst hz; simp [one1]
    · simp [one1, hz]
  have e₂ : Function.update ((one1 hard x).1.1) x ((one1 hard x).1.1 x - 1) = 0 := by
    funext z
    by_cases hz : z = x
    · subst hz; simp [one1]
    · simp [one1, hz]
  have c (h : Bool) : lowC h 1 = 1 := by cases h <;> simp [lowC]
  have s (z : X) : (one1 hard z).1.1 z = 1 := by simp [one1]
  rw [e₁, e₂, if_pos rfl, s, s, c, c, one_mul]

theorem one1_ne {x y : X} (h : x ≠ y) : one1 hard x ≠ one1 hard y := fun e => by
  have := congrFun (congrArg (fun p : Sector hard 1 => p.1.1) e) x
  simp [one1, h] at this

theorem T0_one1 (h : Sys w U β) {x y : X} (hxy : x ≠ y) (hw : 0 < w x y) :
    0 < block (hard := hard) (T0 w U v β) 1 (one1 hard x) (one1 hard y) := by
  have hne : (one1 hard x).1 ≠ (one1 hard y).1 := fun e => one1_ne hxy (Subtype.ext e)
  rw [block, T0, ham_zero, if_neg hne, add_zero, neg_mul_neg]
  refine mul_pos (Complex.zero_lt_real.mpr h.hb) ?_
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x' => ∑ y', (w x' y' : ℂ) *
    hop x' y' (one1 hard x).1 (one1 hard y).1) (fun x' _ => Finset.sum_nonneg fun y' _ =>
      mul_nonneg (Complex.zero_le_real.mpr (h.hw _ _)) (hop_nonneg _ _ _ _)) (Finset.mem_univ x))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y' => (w x y' : ℂ) *
    hop x y' (one1 hard x).1 (one1 hard y).1) (fun y' _ =>
      mul_nonneg (Complex.zero_le_real.mpr (h.hw _ _)) (hop_nonneg _ _ _ _)) (Finset.mem_univ y))
  rw [hop_one1, mul_one]
  exact Complex.zero_lt_real.mpr hw

theorem one1_path (h : Sys w U β) {x y : X} (hc : Relation.ReflTransGen (fun a b => 0 < w a b) x y) :
    Relation.ReflTransGen (fun p q => p ≠ q ∧ 0 < block (hard := hard) (T0 w U v β) 1 p q)
      (one1 hard x) (one1 hard y) := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hb ih =>
    by_cases e : b = c
    · rw [← e]; exact ih
    · exact ih.tail ⟨one1_ne e, T0_one1 h e hb⟩

theorem corr_pos (h : Sys w U β)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) (x y : X) :
    0 < corr hard w U v β x y := by
  obtain ⟨_, h₁, h₂⟩ := tt_real (hard := hard) (v := v) h (mild_hop x y) (hop_nonneg x y)
  refine div_pos (h₂.tsum_pos h₁ 1 ?_) (Zp_pos h)
  have hm := T0_metzler (hard := hard) (v := v) h 1
  have he : 0 < eK w U v β hard 1 (one1 hard y) (one1 hard x) := hm.exp_pos_of_path (one1_path h (hc y x))
  have hn := eK_nn (hard := hard) (v := v) h 1
  have key : 0 < trace (eK w U v β hard 1 * block (hard := hard) (hop x y) 1) := by
    refine lt_of_lt_of_le he ?_
    change _ ≤ ∑ p, (eK w U v β hard 1 * block (hard := hard) (hop x y) 1) p p
    refine le_trans ?_ (Finset.single_le_sum (f := fun p =>
      (eK w U v β hard 1 * block (hard := hard) (hop x y) 1) p p) (fun p _ =>
        (hn.mul (fun p q => hop_nonneg x y p.1 q.1)) p p) (Finset.mem_univ (one1 hard y)))
    rw [Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun q => eK w U v β hard 1 (one1 hard y) q *
      block (hard := hard) (hop x y) 1 q (one1 hard y)) (fun q _ => mul_nonneg (hn _ _) (hop_nonneg _ _ _ _))
        (Finset.mem_univ (one1 hard x)))
    rw [block, hop_one1, mul_one]
  exact (Complex.lt_def.mp key).1

theorem symmCorr_symm (h : Sys w U β) (x y : X) :
    symmCorr hard w U v β x y = symmCorr hard w U v β y x := by
  unfold symmCorr
  by_cases e : x = y
  · subst e; rfl
  · rw [if_neg e, if_neg (Ne.symm e), corr_symm h]

theorem symmCorr_pos (h : Sys w U β)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) (x y : X) :
    0 < symmCorr hard w U v β x y := by
  unfold symmCorr
  split_ifs
  · norm_num
  · have := corr_nonneg (hard := hard) (v := v) h x x
    linarith
  · exact corr_pos h hc x y

end Bec.Soft

#print axioms Bec.Soft.corr_pos
#print axioms Bec.Soft.symm_total
#print axioms Bec.Soft.kt_swap
