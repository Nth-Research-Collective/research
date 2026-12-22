import SoftBound
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The partition trace and its curvature as convergent sums over sectors. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open SecondVar TraceDerivatives Pairing
open GibbsPath (phase phaseJet hasDerivAt_phasePath_trace hasDerivAt_deriv_phasePath_trace)

/-! ### Uniform decay -/

def UD {S : Type} (F : S → ℕ → ℝ) : Prop :=
  ∀ K, ∃ C, 0 ≤ C ∧ ∀ s N, F s N ≤ C * Real.exp (-K * N)

theorem UD.mono {S : Type} {F G : S → ℕ → ℝ} (hF : UD F) (h : ∀ s N, G s N ≤ F s N) : UD G :=
  fun K => by
    obtain ⟨C, c₀, c⟩ := hF K
    exact ⟨C, c₀, fun s N => (h s N).trans (c s N)⟩

theorem UD.mul_EB {S : Type} {F : S → ℕ → ℝ} {f : ℕ → ℝ} (hF : UD F) (hf : EB f)
    (h₀ : ∀ N, 0 ≤ f N) : UD fun s N => F s N * f N := fun K => by
  obtain ⟨L, l₀, l⟩ := hf
  obtain ⟨C, c₀, c⟩ := hF (K + L)
  refine ⟨C * L, mul_nonneg c₀ l₀, fun s N => ?_⟩
  calc F s N * f N ≤ (C * Real.exp (-(K + L) * N)) * (L * Real.exp (L * N)) :=
        mul_le_mul (c s N) (l N) (h₀ N) (by positivity)
    _ = C * L * (Real.exp (-(K + L) * N) * Real.exp (L * N)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem UD.add {S : Type} {F G : S → ℕ → ℝ} (hF : UD F) (hG : UD G) :
    UD fun s N => F s N + G s N := fun K => by
  obtain ⟨C, c₀, c⟩ := hF K
  obtain ⟨D, d₀, d⟩ := hG K
  exact ⟨C + D, add_nonneg c₀ d₀, fun s N => (add_le_add (c s N) (d s N)).trans (by rw [add_mul])⟩

theorem UD.at {S : Type} {F : S → ℕ → ℝ} (hF : UD F) (s : S) : Decay (F s) := fun K => by
  obtain ⟨C, c₀, c⟩ := hF K
  exact ⟨C, c₀, c s⟩

theorem summable_geo (C : ℝ) : Summable fun N : ℕ => C * Real.exp (-1 * N) := by
  refine Summable.mul_left C ?_
  have h : Summable fun N : ℕ => Real.exp (-1) ^ N :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by
      have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this)
  refine h.congr fun N => ?_
  rw [← Real.exp_nat_mul]
  ring_nf

theorem UD.bound {S : Type} {F : S → ℕ → ℝ} (hF : UD F) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ N s, F s N ≤ u N := by
  obtain ⟨C, _, c⟩ := hF 1
  exact ⟨_, summable_geo C, fun N s => c s N⟩

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### Ladder words are mild -/

def EntB (T : Op1 X) : Prop := ∃ K, 0 ≤ K ∧ ∀ p q, ‖ent T p q‖ ≤ K * Real.exp (K * num q)

omit [DecidableEq X] in
theorem EntB.mild {T : Op1 X} (h : EntB T) : Mild fun p q : Config hard => ent T p.1 q.1 := by
  obtain ⟨K, k₀, k⟩ := h
  exact ⟨K, k₀, fun p q => k p.1 q.1⟩

omit [DecidableEq X] in
theorem le_num (q : Occ X) (x : X) : q x ≤ num q :=
  Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

omit [DecidableEq X] in
theorem sqrt_le_exp (q : Occ X) (x : X) : Real.sqrt (q x + 1 : ℕ) ≤ Real.exp (num q) := by
  have h₁ : (q x : ℝ) ≤ num q := by exact_mod_cast le_num q x
  have h₂ := nat_le_exp (num q)
  have h₃ : Real.sqrt (q x + 1 : ℕ) ≤ (q x + 1 : ℕ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (q x)]
  push_cast at h₃ ⊢
  linarith

theorem lowC_le_exp (q : Occ X) (x : X) : ‖lowC (hard x) (q x)‖ ≤ Real.exp (num q) :=
  (norm_lowC _ _).trans ((Real.sqrt_le_sqrt (by push_cast; linarith)).trans (sqrt_le_exp q x))
theorem raiC_le_exp (q : Occ X) (x : X) : ‖raiC (hard x) (q x)‖ ≤ Real.exp (num q) :=
  (norm_raiC _ _).trans (sqrt_le_exp q x)

theorem EntB.one : EntB (1 : Op1 X) := ⟨1, by norm_num, fun p q => by
  rw [ent_one]
  have : 1 ≤ 1 * Real.exp (1 * num q) := by
    rw [one_mul, one_mul]
    exact Real.one_le_exp (Nat.cast_nonneg _)
  split_ifs
  · simpa using this
  · simp; positivity⟩

theorem ent_mul_rai (S : Op1 X) (y : X) (p q : Occ X) : ent (S * rai hard y) p q =
    raiC (hard y) (q y) * ent S p (Function.update q y (q y + 1)) := by
  rw [ent, rai, act_mul_single (loc_single y _ _ q)]
  rfl

theorem EntB.mul_low {S : Op1 X} (h : EntB S) (y : X) : EntB (S * low hard y) := by
  obtain ⟨K, k₀, k⟩ := h
  refine ⟨K + 1, by positivity, fun p q => ?_⟩
  rw [ent_mul_low, norm_mul]
  have hn : (num (Function.update q y (q y - 1)) : ℝ) ≤ num q := by
    have := num_update q y (q y - 1)
    exact_mod_cast (by omega : num (Function.update q y (q y - 1)) ≤ num q)
  have h₁ : K * Real.exp (K * num (Function.update q y (q y - 1))) ≤
      (K + 1) * Real.exp (K * num q) := by
    gcongr
    linarith
  calc _ ≤ Real.exp (num q) * ((K + 1) * Real.exp (K * num q)) :=
        mul_le_mul (lowC_le_exp q y) ((k _ _).trans h₁) (norm_nonneg _) (Real.exp_pos _).le
    _ = (K + 1) * (Real.exp (num q) * Real.exp (K * num q)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem EntB.mul_rai {S : Op1 X} (h : EntB S) (y : X) : EntB (S * rai hard y) := by
  obtain ⟨K, k₀, k⟩ := h
  let L := (K + 1) * Real.exp K
  have e₁ : 1 ≤ Real.exp K := Real.one_le_exp k₀
  have hL : K + 1 ≤ L := by
    have : (K + 1) * 1 ≤ (K + 1) * Real.exp K := by gcongr
    linarith
  refine ⟨L, by linarith, fun p q => ?_⟩
  rw [ent_mul_rai, norm_mul]
  have hn : (num (Function.update q y (q y + 1)) : ℝ) = num q + 1 := by
    have := num_update q y (q y + 1)
    exact_mod_cast (by omega : num (Function.update q y (q y + 1)) = num q + 1)
  have hq : (0 : ℝ) ≤ num q := Nat.cast_nonneg _
  calc _ ≤ Real.exp (num q) * (K * Real.exp (K * (num q + 1))) := by
        rw [← hn]
        exact mul_le_mul (raiC_le_exp q y) (k _ _) (norm_nonneg _) (Real.exp_pos _).le
    _ = K * Real.exp K * Real.exp ((K + 1) * num q) := by
        rw [show K * ((num q : ℝ) + 1) = K + K * num q by ring, Real.exp_add,
          show (K + 1) * (num q : ℝ) = num q + K * num q by ring, Real.exp_add]
        ring
    _ ≤ L * Real.exp (L * num q) := by
        have h₁ : K * Real.exp K ≤ L := by
          have : K * Real.exp K ≤ (K + 1) * Real.exp K := by gcongr; linarith
          exact this
        have h₂ : (K + 1) * (num q : ℝ) ≤ L * num q := mul_le_mul_of_nonneg_right hL hq
        exact mul_le_mul h₁ (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le (by linarith)

theorem EntB.low (x : X) : EntB (low hard x) := by simpa using EntB.one.mul_low (hard := hard) x
theorem EntB.rai (x : X) : EntB (rai hard x) := by simpa using EntB.one.mul_rai (hard := hard) x

theorem mild_hop (x y : X) : Mild (hop (hard := hard) x y) := by
  have h := ((EntB.rai (hard := hard) x).mul_low (hard := hard) y).mild (hard := hard)
  obtain ⟨K, k₀, k⟩ := h
  exact ⟨K, k₀, fun p q => by rw [hop_eq]; exact k p q⟩

/-! ### Uniform bounds for the Gibbs weight -/

section
variable (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (β : ℝ)

/-- The standing hypotheses on the parameters. -/
structure Sys : Prop where
  hb : 0 < β
  hU : ∀ x, 0 < U x
  hw : ∀ x y, 0 ≤ w x y
  hs : ∀ x y, w x y = w y x
  hd : ∀ x, w x x = 0

variable {w U v a β}

theorem expG_UD (h : Sys w U β) : UD fun s N => ‖NormedSpace.exp (G1 w U v a β hard s N)‖ := by
  intro K
  obtain ⟨C, hC⟩ := G1_bound (hard := hard) w U v β h.hb h.hw h.hd h.hU K
  refine ⟨Real.exp C, (Real.exp_pos _).le, fun s N => ?_⟩
  rw [← Real.exp_add]
  refine norm_exp_le_of_rows (G1_diag_im w U v a β h.hd s N) fun p => ?_
  exact (hC a s N p).trans (by linarith)

theorem trace_UD (h : Sys w U β) {T : ℝ → (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ}
    {t : ℕ → ℝ} (ht : EB t) (hT : ∀ s N, ‖T s N‖ ≤ t N) :
    UD fun s N => ‖trace (NormedSpace.exp (G1 w U v a β hard s N) * T s N)‖ := by
  have t₀ (N : ℕ) : 0 ≤ t N := (norm_nonneg _).trans (hT 0 N)
  refine ((expG_UD (hard := hard) (v := v) (a := a) h).mul_EB
    ((card_EB (hard := hard)).mul ht t₀) fun N => mul_nonneg (Nat.cast_nonneg _) (t₀ N)).mono
    fun s N => ?_
  calc _ ≤ Fintype.card (Sector hard N) * (‖NormedSpace.exp (G1 w U v a β hard s N)‖ * ‖T s N‖) :=
        (norm_trace_le _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _))
    _ ≤ Fintype.card (Sector hard N) * (‖NormedSpace.exp (G1 w U v a β hard s N)‖ * t N) := by
        gcongr
        exact hT s N
    _ = _ := by ring

theorem pair_UD (h : Sys w U β) {T W : ℝ → (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ}
    {t r : ℕ → ℝ} (ht : EB t) (hT : ∀ s N, ‖T s N‖ ≤ t N) (hr : EB r) (hW : ∀ s N, ‖W s N‖ ≤ r N) :
    UD fun s N => ‖pair (G1 w U v a β hard s N) (T s N) (W s N)‖ := by
  have t₀ (N : ℕ) : 0 ≤ t N := (norm_nonneg _).trans (hT 0 N)
  have r₀ (N : ℕ) : 0 ≤ r N := (norm_nonneg _).trans (hW 0 N)
  intro K
  have hE : EB fun N => (Fintype.card (Sector hard N) : ℝ) * (t N * r N) :=
    (card_EB (hard := hard)).mul (ht.mul hr r₀) fun N => mul_nonneg (t₀ N) (r₀ N)
  obtain ⟨L, l₀, l⟩ := hE
  obtain ⟨C, hC⟩ := G1_bound (hard := hard) w U v β h.hb h.hw h.hd h.hU (K + L)
  refine ⟨Real.exp C * L, by positivity, fun s N => ?_⟩
  have hp := norm_pair_le (Y := T s N) (W := W s N) (G1_diag_im w U v a β h.hd s N)
    (hC a s N)
  calc _ ≤ Fintype.card (Sector hard N) * (Real.exp (C - (K + L) * N) * ‖T s N‖ * ‖W s N‖) := hp
    _ ≤ Fintype.card (Sector hard N) * (Real.exp (C - (K + L) * N) * t N * r N) := by
        gcongr
        · exact mul_nonneg (Real.exp_pos _).le (t₀ N)
        · exact hT s N
        · exact hW s N
    _ = Real.exp (C - (K + L) * N) * (Fintype.card (Sector hard N) * (t N * r N)) := by ring
    _ ≤ Real.exp (C - (K + L) * N) * (L * Real.exp (L * N)) :=
        mul_le_mul_of_nonneg_left (l N) (Real.exp_pos _).le
    _ = L * (Real.exp (C - (K + L) * N) * Real.exp (L * N)) := by ring
    _ = L * (Real.exp C * Real.exp (-K * N)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = _ := by ring

/-! ### Derivatives of the sector sums -/

/-- The `k`th derivative of the generator. -/
def Gd (w a : X → X → ℝ) (β : ℝ) (hard : X → Bool) (k : ℕ) (s : ℝ) (N : ℕ) :
    Matrix (Sector hard N) (Sector hard N) ℂ :=
  phaseJet (Kg w β hard N) (fun u _ _ => a u.1 u.2) k s

theorem Gd_bound (w a : X → X → ℝ) (β : ℝ) (k : ℕ) :
    ∃ t, EB t ∧ ∀ s N, ‖Gd w a β hard k s N‖ ≤ t N := by
  refine ⟨fun N => ∑ u : X × X, |a u.1 u.2| ^ k * |β * w u.1 u.2| *
    ‖block (hop (hard := hard) u.1 u.2) N‖, EB.sum _ fun u _ => ?_, fun s N => ?_⟩
  · exact (EB.const _).mul (mild_hop u.1 u.2).block fun N => norm_nonneg _
  · have e : Gd w a β hard k s N = ∑ u : X × X, (((a u.1 u.2 : ℂ) * Complex.I) ^ k *
        phase (a u.1 u.2) s) • Kg w β hard N u := by
      ext p q
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun u _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [Kg, norm_smul, norm_smul, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, phase,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]

variable (w U v a β) in
def ZN (hard : X → Bool) (s : ℝ) (N : ℕ) : ℝ := (trace (NormedSpace.exp (G1 w U v a β hard s N))).re

theorem partition_eq (s : ℝ) : partition hard w U v a β s = ∑' N, ZN w U v a β hard s N := by
  unfold partition ZN heat
  simp only [G1_eq]

variable (w U v a β) in
def ZN1 (hard : X → Bool) (s : ℝ) (N : ℕ) : ℝ :=
  realTrace (NormedSpace.exp (G1 w U v a β hard s N) * Gd w a β hard 1 s N)
variable (w U v a β) in
def ZN2 (hard : X → Bool) (s : ℝ) (N : ℕ) : ℝ :=
  realTrace (NormedSpace.exp (G1 w U v a β hard s N) * Gd w a β hard 2 s N +
    TraceDerivatives.kernel (G1 w U v a β hard s N) (G1 w U v a β hard s N) (Gd w a β hard 1 s N) *
      Gd w a β hard 1 s N)

theorem hasDerivAt_ZN (N : ℕ) (s : ℝ) :
    HasDerivAt (fun s => ZN w U v a β hard s N) (ZN1 w U v a β hard s N) s :=
  hasDerivAt_phasePath_trace (Dg U v β hard N) (Kg w β hard N) (fun u _ _ => a u.1 u.2) s

theorem hasDerivAt_ZN1 (N : ℕ) (s : ℝ) :
    HasDerivAt (fun s => ZN1 w U v a β hard s N) (ZN2 w U v a β hard s N) s := by
  have h := hasDerivAt_deriv_phasePath_trace (Dg U v β hard N) (Kg w β hard N)
    (fun u _ _ => a u.1 u.2) s
  have e : (fun s => ZN1 w U v a β hard s N) = deriv fun s => ZN w U v a β hard s N :=
    funext fun s => (hasDerivAt_ZN N s).deriv.symm
  rw [e]
  exact h

theorem ZN_summable (h : Sys w U β) (s : ℝ) : Summable fun N => ZN w U v a β hard s N := by
  have := trace_UD (hard := hard) (v := v) (a := a) h (T := fun _ N => 1)
    (card_EB (hard := hard) |>.add (EB.const 1)) fun s N =>
      (norm_le_card (T := (1 : Matrix (Sector hard N) (Sector hard N) ℂ)) zero_le_one fun p q => by
        rw [Matrix.one_apply]; split_ifs <;> simp).trans (by simp)
  obtain ⟨u, hu, hle⟩ := this.bound
  refine Summable.of_norm_bounded hu fun N => ?_
  refine le_trans ?_ (hle N s)
  rw [Matrix.mul_one, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem ZN1_bound (h : Sys w U β) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ N s, ‖ZN1 w U v a β hard s N‖ ≤ u N := by
  obtain ⟨t, ht, hT⟩ := Gd_bound (hard := hard) w a β 1
  obtain ⟨u, hu, hle⟩ := (trace_UD (hard := hard) (v := v) (a := a) h ht hT).bound
  refine ⟨u, hu, fun N s => le_trans ?_ (hle N s)⟩
  rw [ZN1, realTrace_apply, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem ZN2_bound (h : Sys w U β) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ N s, ‖ZN2 w U v a β hard s N‖ ≤ u N := by
  obtain ⟨t, ht, hT⟩ := Gd_bound (hard := hard) w a β 1
  obtain ⟨t₂, ht₂, hT₂⟩ := Gd_bound (hard := hard) w a β 2
  obtain ⟨u, hu, hle⟩ := ((trace_UD (hard := hard) (v := v) (a := a) h ht₂ hT₂).add
    (pair_UD (hard := hard) (v := v) (a := a) h ht hT ht hT)).bound
  refine ⟨u, hu, fun N s => le_trans ?_ (hle N s)⟩
  rw [ZN2, realTrace_apply, Real.norm_eq_abs, trace_add]
  exact (Complex.abs_re_le_norm _).trans (norm_add_le _ _)

theorem hasDerivAt_partition' (h : Sys w U β) (s : ℝ) :
    HasDerivAt (partition hard w U v a β) (∑' N, ZN1 w U v a β hard s N) s := by
  obtain ⟨u, hu, hle⟩ := ZN1_bound (hard := hard) (v := v) (a := a) h
  have := hasDerivAt_tsum hu (fun N s => hasDerivAt_ZN (w := w) (U := U) (v := v) (a := a) (β := β)
    (hard := hard) N s) hle (ZN_summable h 0) s
  rwa [show partition hard w U v a β = fun s => ∑' N, ZN w U v a β hard s N from
    funext partition_eq]

theorem deriv_partition (h : Sys w U β) :
    deriv (partition hard w U v a β) = fun s => ∑' N, ZN1 w U v a β hard s N :=
  funext fun s => (hasDerivAt_partition' h s).deriv

theorem hasDerivAt_deriv_partition' (h : Sys w U β) (s : ℝ) :
    HasDerivAt (deriv (partition hard w U v a β)) (∑' N, ZN2 w U v a β hard s N) s := by
  obtain ⟨u₁, hu₁, hle₁⟩ := ZN1_bound (hard := hard) (v := v) (a := a) h
  obtain ⟨u, hu, hle⟩ := ZN2_bound (hard := hard) (v := v) (a := a) h
  rw [deriv_partition h]
  exact hasDerivAt_tsum hu (fun N s => hasDerivAt_ZN1 (w := w) (U := U) (v := v) (a := a) (β := β)
    (hard := hard) N s) hle (Summable.of_norm_bounded hu₁ fun N => hle₁ N 0) s

end

end Bec.Soft

#print axioms Bec.Soft.hasDerivAt_deriv_partition'
