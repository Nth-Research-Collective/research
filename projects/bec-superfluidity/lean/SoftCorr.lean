import SoftSum
import SoftQuad
import Corr

/-! One-copy correlations, their symmetry and positivity. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone SecondVar Pairing

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### Mild kernels -/

section Mild
variable {S T : Config hard → Config hard → ℂ}

omit [DecidableEq X] in
theorem Mild.add (hS : Mild S) (hT : Mild T) : Mild fun p q => S p q + T p q := by
  obtain ⟨K, k₀, k⟩ := hS
  obtain ⟨L, l₀, l⟩ := hT
  refine ⟨K + L, add_nonneg k₀ l₀, fun p q => (norm_add_le _ _).trans ?_⟩
  have hq : (0 : ℝ) ≤ number q := Nat.cast_nonneg _
  have h₁ : Real.exp (K * number q) ≤ Real.exp ((K + L) * number q) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h₂ : Real.exp (L * number q) ≤ Real.exp ((K + L) * number q) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc _ ≤ K * Real.exp (K * number q) + L * Real.exp (L * number q) := add_le_add (k p q) (l p q)
    _ ≤ K * Real.exp ((K + L) * number q) + L * Real.exp ((K + L) * number q) := by gcongr
    _ = _ := by ring

omit [DecidableEq X] in
theorem Mild.smul (hS : Mild S) (c : ℂ) : Mild fun p q => c * S p q := by
  obtain ⟨K, k₀, k⟩ := hS
  refine ⟨(‖c‖ + 1) * K, by positivity, fun p q => ?_⟩
  have hc : 0 ≤ ‖c‖ := norm_nonneg c
  have hq : (0 : ℝ) ≤ number q := Nat.cast_nonneg _
  have h₁ : Real.exp (K * number q) ≤ Real.exp ((‖c‖ + 1) * K * number q) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hq)
    nlinarith
  rw [norm_mul]
  calc _ ≤ ‖c‖ * (K * Real.exp (K * number q)) := mul_le_mul_of_nonneg_left (k p q) hc
    _ ≤ (‖c‖ + 1) * (K * Real.exp ((‖c‖ + 1) * K * number q)) := by gcongr; linarith
    _ = _ := by ring

omit [DecidableEq X] in
theorem Mild.zero : Mild fun (_ _ : Config hard) => (0 : ℂ) := ⟨0, le_rfl, fun _ _ => by simp⟩

omit [DecidableEq X] in
theorem Mild.sum {ι : Type} (s : Finset ι) {f : ι → Config hard → Config hard → ℂ}
    (h : ∀ i, Mild (f i)) : Mild fun p q => ∑ i ∈ s, f i p q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mild.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Mild

/-- The identity kernel and the kernel of a ladder word. -/
def del (p q : Config hard) : ℂ := if p = q then 1 else 0
def word (hard : X → Bool) (T : Op1 X) (p q : Config hard) : ℂ := ent T p.1 q.1

theorem del_eq : (del : Config hard → Config hard → ℂ) = word hard 1 := by
  funext p q
  rw [del, word, ent_one]
  exact if_congr Subtype.ext_iff rfl rfl

theorem hop_word (x y : X) : hop (hard := hard) x y = word hard (rai hard x * low hard y) := by
  funext p q
  exact hop_eq x y p q

theorem mild_del : Mild (del : Config hard → Config hard → ℂ) := by
  rw [del_eq]; exact EntB.one.mild

theorem mild_words (x y : X) : Mild (word hard (rai hard x * low hard y)) ∧
    Mild (word hard (low hard x * rai hard y)) ∧ Mild (word hard (rai hard x * rai hard y)) ∧
    Mild (word hard (low hard x * low hard y)) :=
  ⟨((EntB.rai x).mul_low y).mild, ((EntB.low x).mul_rai y).mild, ((EntB.rai x).mul_rai y).mild,
    ((EntB.low x).mul_low y).mild⟩

theorem block_del (N : ℕ) : block (hard := hard) del N = 1 := by
  ext p q
  rw [block, del, Matrix.one_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-! ### The generator at zero phase -/

section
variable (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (β : ℝ)

/-- The generator and the current kernel. -/
def T0 (p q : Config hard) : ℂ := -β * ham w U v (fun _ _ => 0) 0 p q
def J0 (p q : Config hard) : ℂ := ∑ x, ∑ y, ((w x y * a x y : ℝ) : ℂ) * hop x y p q
def P0 (p q : Config hard) : ℂ := ∑ x, ∑ y, ((w x y * a x y ^ 2 : ℝ) : ℂ) * hop x y p q

theorem np_hop (x y : X) : NP (hop (hard := hard) x y) := fun p q h => by
  rw [hop_eq] at h
  have := ((Sh1.rai x).mul (Sh1.low y) p.1 q.1 q.2 h).2
  change num p.1 = num q.1
  omega

theorem np_T0 : NP (T0 w U v β : Config hard → Config hard → ℂ) := fun p q h => by
  by_contra hne
  have hpq : p ≠ q := fun e => hne (by rw [e])
  apply h
  rw [T0, ham_zero, if_neg hpq]
  have : ∑ x, ∑ y, (w x y : ℂ) * hop x y p q = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      have : hop x y p q = 0 := by
        by_contra h'
        exact hne (np_hop x y p q h')
      rw [this, mul_zero]
  rw [this]
  simp

theorem np_J0 : NP (J0 w a : Config hard → Config hard → ℂ) := fun p q h => by
  by_contra hne
  refine h (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_)
  have : hop x y p q = 0 := by
    by_contra h'
    exact hne (np_hop x y p q h')
  rw [this, mul_zero]

theorem mild_J0 : Mild (J0 w a : Config hard → Config hard → ℂ) :=
  Mild.sum _ fun x => Mild.sum _ fun y => (mild_hop x y).smul _
theorem mild_P0 : Mild (P0 w a : Config hard → Config hard → ℂ) :=
  Mild.sum _ fun x => Mild.sum _ fun y => (mild_hop x y).smul _

theorem ham_phase_zero (p q : Config hard) : ham w U v a 0 p q = ham w U v (fun _ _ => 0) 0 p q := by
  simp [ham]

theorem block_T0 (N : ℕ) : block (hard := hard) (T0 w U v β) N = G1 w U v a β hard 0 N := by
  rw [G1_eq]
  ext p q
  rw [Matrix.smul_apply, block, block, T0, ham_phase_zero w U v a, smul_eq_mul]

theorem block_T0' (s : ℝ) (N : ℕ) : block (hard := hard) (T0 w U v β) N =
    G1 w U v (fun _ _ => 0) β hard s N := by
  rw [G1_eq]
  ext p q
  rw [Matrix.smul_apply, block, block, T0, smul_eq_mul]
  congr 1
  simp [ham]

theorem heat_zero (N : ℕ) : heat (hard := hard) (ham w U v (fun _ _ => 0) 0) β N =
    NormedSpace.exp (block (T0 w U v β) N) := rfl

theorem block₂_T0 (M : ℕ) : block₂ (hard := hard) (double (T0 w U v β)) M = A2 w U v β hard M := by
  ext p q
  rw [A2, Matrix.smul_apply, block₂, block₂, double, double, T0, T0, smul_eq_mul]
  ring

theorem block₂_J0 (M : ℕ) : block₂ (hard := hard) (double (J0 w a)) M = curA w a hard M := by
  ext p q
  rw [curA, Matrix.sum_apply, block₂, double, J0, J0, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, ← block₂_hop, block₂, double, smul_eq_mul]
  ring

/-- The two families of sector matrices. -/
def eK (hard : X → Bool) (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  NormedSpace.exp (block (T0 w U v β) N)
def kK (hard : X → Bool) (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  TraceDerivatives.kernel (block (T0 w U v β) N) (block (T0 w U v β) N) (block (J0 w a) N)

variable {w U v a β}

theorem sum_entries_le {N : ℕ} {T : Matrix (Sector hard N) (Sector hard N) ℂ} {c : ℝ}
    (h : ∀ p q, ‖T p q‖ ≤ c) : ∑ p, ∑ q, ‖T p q‖ ≤
      Fintype.card (Sector hard N) * (Fintype.card (Sector hard N) * c) := by
  have h₁ : ∀ p ∈ Finset.univ, ∑ q, ‖T p q‖ ≤ Fintype.card (Sector hard N) * c := fun p _ => by
    simpa using Finset.sum_le_card_nsmul _ _ _ fun q (_ : q ∈ Finset.univ) => h p q
  simpa using Finset.sum_le_card_nsmul _ _ _ h₁

theorem exp_decay (h : Sys w U β) : Decay fun N => ‖eK w U v β hard N‖ := by
  have := (expG_UD (hard := hard) (v := v) (a := fun _ _ => 0) h).at 0
  simpa only [eK, block_T0' w U v β 0] using this

theorem light_exp (h : Sys w U β) : Light (eK w U v β hard) := by
  have hc := card_EB (hard := hard)
  have hc₀ (N : ℕ) : (0 : ℝ) ≤ Fintype.card (Sector hard N) := Nat.cast_nonneg _
  refine Decay.mono ((exp_decay (hard := hard) (v := v) h).mul_EB (hc.mul hc hc₀)
    fun N => mul_nonneg (hc₀ N) (hc₀ N)) fun N => ?_
  exact (sum_entries_le fun p q => norm_entry_le (eK w U v β hard N) p q).trans (by linarith)

theorem light_kernel (h : Sys w U β) : Light (kK w U v a β hard) := by
  have hc := card_EB (hard := hard)
  have hc₀ (N : ℕ) : (0 : ℝ) ≤ Fintype.card (Sector hard N) := Nat.cast_nonneg _
  have hJ := (mild_J0 (hard := hard) w a).block
  intro K
  have hE : EB fun N => ((Fintype.card (Sector hard N) : ℝ) * Fintype.card (Sector hard N)) *
      (((Fintype.card (Sector hard N) : ℝ) * Fintype.card (Sector hard N)) *
        ‖block (J0 w a) N‖) :=
    (hc.mul hc hc₀).mul ((hc.mul hc hc₀).mul hJ fun N => norm_nonneg _) fun N => by positivity
  obtain ⟨L, l₀, l⟩ := hE
  obtain ⟨C, hC⟩ := G1_bound (hard := hard) w U v β h.hb h.hw h.hd h.hU (K + L)
  refine ⟨Real.exp C * L, by positivity, fun N => ?_⟩
  have hent (p q : Sector hard N) : ‖kK w U v a β hard N p q‖ ≤ Fintype.card (Sector hard N) *
      (Real.exp (C - (K + L) * N) * ‖block (hard := hard) (J0 w a) N‖ *
        Fintype.card (Sector hard N)) := by
    have e : kK w U v a β hard N p q = pair (block (T0 w U v β) N) (block (J0 w a) N)
        (Matrix.single q p 1) := by
      rw [pair, Matrix.trace_mul_single]
      exact (mul_one _).symm
    rw [e, block_T0 w U v a β]
    refine (norm_pair_le (G1_diag_im w U v a β h.hd 0 N) (hC a 0 N)).trans ?_
    gcongr
    refine (norm_le_card zero_le_one fun i j => ?_).trans (mul_one _).le
    rw [Matrix.single_apply]
    split_ifs <;> simp
  refine (sum_entries_le hent).trans ?_
  calc _ = Real.exp (C - (K + L) * N) * (((Fintype.card (Sector hard N) : ℝ) *
        Fintype.card (Sector hard N)) * (((Fintype.card (Sector hard N) : ℝ) *
        Fintype.card (Sector hard N)) * ‖block (J0 w a) N‖)) := by ring
    _ ≤ Real.exp (C - (K + L) * N) * (L * Real.exp (L * N)) :=
        mul_le_mul_of_nonneg_left (l N) (Real.exp_pos _).le
    _ = L * (Real.exp (C - (K + L) * N) * Real.exp (L * N)) := by ring
    _ = L * (Real.exp C * Real.exp (-K * N)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = _ := by ring

/-! ### Weighted totals -/

variable (w U v a β) in
def tt (S : Config hard → Config hard → ℂ) : ℂ := ∑' z, wt (eK w U v β hard) S z
variable (w U v a β) in
def kt (S : Config hard → Config hard → ℂ) : ℂ := ∑' z, wt (kK w U v a β hard) S z

theorem tt_hasSum (h : Sys w U β) {S : Config hard → Config hard → ℂ} (hS : Mild S) :
    HasSum (fun N => trace (eK w U v β hard N * block S N)) (tt w U v β S) :=
  wt_hasSum (light_exp h) hS

theorem kt_hasSum (h : Sys w U β) {S : Config hard → Config hard → ℂ} (hS : Mild S) :
    HasSum (fun N => pair (block (T0 w U v β) N) (block (J0 w a) N) (block S N)) (kt w U v a β S) :=
  wt_hasSum (light_kernel h) hS

theorem tt_add (h : Sys w U β) {S T : Config hard → Config hard → ℂ} (hS : Mild S) (hT : Mild T) :
    tt w U v β (fun p q => S p q + T p q) = tt w U v β S + tt w U v β T := by
  refine (tt_hasSum h (hS.add hT)).unique (((tt_hasSum h hS).add (tt_hasSum h hT)).congr_fun
    fun N => ?_)
  rw [← trace_add, ← Matrix.mul_add]
  rfl

theorem kt_add (h : Sys w U β) {S T : Config hard → Config hard → ℂ} (hS : Mild S) (hT : Mild T) :
    kt w U v a β (fun p q => S p q + T p q) = kt w U v a β S + kt w U v a β T := by
  refine (kt_hasSum h (hS.add hT)).unique (((kt_hasSum h hS).add (kt_hasSum h hT)).congr_fun
    fun N => ?_)
  rw [← pair_add_right]
  rfl

/-- A kernel that changes the particle number has zero total against any family. -/
theorem wt_shift_zero (κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ)
    {S : Config hard → Config hard → ℂ} (hS : ∀ p q, S p q ≠ 0 → number p ≠ number q) :
    ∑' z, wt κ S z = 0 := by
  refine (tsum_congr fun z => ?_).trans tsum_zero
  by_contra hne
  exact hS _ _ (right_ne_zero_of_mul hne) (wt_ne z hne).symm

/-! ### Transposition -/

theorem T0_symm (h : Sys w U β) (N : ℕ) :
    (block (hard := hard) (T0 w U v β) N)ᵀ = block (T0 w U v β) N := by
  ext p q
  rw [Matrix.transpose_apply, block, block, T0, T0, ham_zero, ham_zero]
  congr 2
  · congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h.hs, hop_symm]
  · by_cases e : p.1 = q.1
    · rw [e]
    · rw [if_neg e, if_neg (Ne.symm e)]

theorem J0_anti (h : Sys w U β) (ha : IsAntisymm a) (N : ℕ) :
    (block (hard := hard) (J0 w a) N)ᵀ = -block (J0 w a) N := by
  ext p q
  rw [Matrix.transpose_apply, Matrix.neg_apply, block, block, J0, J0, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h.hs, hop_symm, ha]
  push_cast
  ring

theorem hop_transpose' (x y : X) (N : ℕ) :
    (block (hard := hard) (hop x y) N)ᵀ = block (hop y x) N := by
  ext p q
  exact hop_symm x y q.1 p.1

theorem exp_symm (h : Sys w U β) (N : ℕ) : (eK w U v β hard N)ᵀ = eK w U v β hard N := by
  rw [eK, ← Matrix.exp_transpose, T0_symm h]

theorem trace_transpose_swap (h : Sys w U β) (N : ℕ) (S : Matrix (Sector hard N) (Sector hard N) ℂ) :
    trace (eK w U v β hard N * Sᵀ) = trace (eK w U v β hard N * S) := by
  conv_lhs => rw [← exp_symm h, ← Matrix.transpose_mul, trace_transpose, trace_mul_comm]

/-- The current pairing changes sign under transposition. -/
theorem pair_transpose {n : Type} [Fintype n] [DecidableEq n] {A Y : Matrix n n ℂ} (hA : Aᵀ = A)
    (hY : Yᵀ = -Y) (S : Matrix n n ℂ) : pair A Y Sᵀ = -pair A Y S := by
  have h₁ := Kernel.hasDerivAt_trace_line A Y Sᵀ
  have h₂ := Gibbs.hasDerivAt_reflect (Kernel.hasDerivAt_trace_line A Y S)
  refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  change trace (NormedSpace.exp (A + s • Y) * Sᵀ) = trace (NormedSpace.exp (A + (-s) • Y) * S)
  have e : A + (-s) • Y = (A + s • Y)ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, hA, hY, smul_neg, neg_smul]
  rw [e, Matrix.exp_transpose, ← trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    trace_mul_comm]

theorem tt_hop_symm (h : Sys w U β) (x y : X) :
    tt w U v β (hop (hard := hard) x y) = tt w U v β (hop (hard := hard) y x) := by
  refine (tt_hasSum h (mild_hop x y)).unique ((tt_hasSum h (mild_hop y x)).congr_fun fun N => ?_)
  rw [← trace_transpose_swap h, hop_transpose']

theorem kt_hop_anti (h : Sys w U β) (ha : IsAntisymm a) (x y : X) :
    kt w U v a β (hop (hard := hard) x y) = -kt w U v a β (hop (hard := hard) y x) := by
  refine (kt_hasSum h (mild_hop x y)).unique ((kt_hasSum h (mild_hop y x)).neg.congr_fun fun N => ?_)
  rw [← hop_transpose' y x, pair_transpose (T0_symm h N) (J0_anti h ha N)]

theorem kt_del (h : Sys w U β) (ha : IsAntisymm a) :
    kt w U v a β (del : Config hard → Config hard → ℂ) = 0 := by
  refine (kt_hasSum h mild_del).unique (hasSum_zero.congr_fun fun N => ?_)
  have := pair_transpose (T0_symm (hard := hard) (v := v) h N) (J0_anti h ha N) 1
  rw [Matrix.transpose_one] at this
  rw [block_del]
  exact self_eq_neg.mp this

theorem tt_J0 (h : Sys w U β) (ha : IsAntisymm a) :
    tt w U v β (J0 w a : Config hard → Config hard → ℂ) = 0 := by
  refine (tt_hasSum h (mild_J0 w a)).unique (hasSum_zero.congr_fun fun N => ?_)
  have := trace_transpose_swap (hard := hard) (v := v) h N (block (J0 w a) N)
  rw [J0_anti h ha, Matrix.mul_neg, trace_neg] at this
  exact self_eq_neg.mp this.symm

end

end Bec.Soft

#print axioms Bec.Soft.light_kernel
#print axioms Bec.Soft.kt_hop_anti
