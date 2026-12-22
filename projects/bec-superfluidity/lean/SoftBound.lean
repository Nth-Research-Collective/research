import SoftBlock
import SecondVar
import Mathlib.Analysis.SpecificLimits.Basic

/-! Decay of the Gibbs weight in the particle number. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

/-! ### Decay and growth classes -/

/-- At most exponential growth. -/
def EB (f : ℕ → ℝ) : Prop := ∃ K, 0 ≤ K ∧ ∀ N, f N ≤ K * Real.exp (K * N)
/-- Faster than exponential decay. -/
def Decay (g : ℕ → ℝ) : Prop := ∀ K, ∃ C, 0 ≤ C ∧ ∀ N, g N ≤ C * Real.exp (-K * N)

theorem EB.mono {f g : ℕ → ℝ} (hf : EB f) (h : ∀ N, g N ≤ f N) : EB g := by
  obtain ⟨K, h₀, h₁⟩ := hf
  exact ⟨K, h₀, fun N => (h N).trans (h₁ N)⟩

theorem EB.of {f : ℕ → ℝ} {A B : ℝ} (h : ∀ N, f N ≤ A * Real.exp (B * N)) : EB f := by
  refine ⟨max 0 (max A B), le_max_left _ _, fun N => (h N).trans ?_⟩
  have h₀ : (0 : ℝ) ≤ max 0 (max A B) := le_max_left _ _
  have h₁ : A ≤ max 0 (max A B) := (le_max_left A B).trans (le_max_right _ _)
  have h₂ : B ≤ max 0 (max A B) := (le_max_right A B).trans (le_max_right _ _)
  have h₃ : B * N ≤ max 0 (max A B) * N := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg N)
  calc A * Real.exp (B * N) ≤ max 0 (max A B) * Real.exp (B * N) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) h₀

theorem EB.const (c : ℝ) : EB fun _ => c := EB.of (A := c) (B := 0) fun N => by simp

theorem EB.add {f g : ℕ → ℝ} (hf : EB f) (hg : EB g) : EB fun N => f N + g N := by
  obtain ⟨K, k₀, k⟩ := hf
  obtain ⟨L, l₀, l⟩ := hg
  refine EB.of (A := K + L) (B := K + L) fun N => ?_
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h₁ : Real.exp (K * N) ≤ Real.exp ((K + L) * N) := Real.exp_le_exp.mpr (by nlinarith)
  have h₂ : Real.exp (L * N) ≤ Real.exp ((K + L) * N) := Real.exp_le_exp.mpr (by nlinarith)
  calc f N + g N ≤ K * Real.exp (K * N) + L * Real.exp (L * N) := add_le_add (k N) (l N)
    _ ≤ K * Real.exp ((K + L) * N) + L * Real.exp ((K + L) * N) := by gcongr
    _ = _ := by ring

theorem EB.mul {f g : ℕ → ℝ} (hf : EB f) (hg : EB g) (h₀ : ∀ N, 0 ≤ g N) :
    EB fun N => f N * g N := by
  obtain ⟨K, k₀, k⟩ := hf
  obtain ⟨L, l₀, l⟩ := hg
  refine EB.of (A := K * L) (B := K + L) fun N => ?_
  calc f N * g N ≤ (K * Real.exp (K * N)) * (L * Real.exp (L * N)) :=
        mul_le_mul (k N) (l N) (h₀ N) (by positivity)
    _ = K * L * (Real.exp (K * N) * Real.exp (L * N)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem EB.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, EB (f i)) :
    EB fun N => ∑ i ∈ s, f i N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EB.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Decay.mono {g h : ℕ → ℝ} (hg : Decay g) (hle : ∀ N, h N ≤ g N) : Decay h := fun K => by
  obtain ⟨C, c₀, c⟩ := hg K
  exact ⟨C, c₀, fun N => (hle N).trans (c N)⟩

theorem Decay.mul_EB {g f : ℕ → ℝ} (hg : Decay g) (hf : EB f) (h₀ : ∀ N, 0 ≤ f N) :
    Decay fun N => g N * f N := fun K => by
  obtain ⟨L, l₀, l⟩ := hf
  obtain ⟨C, c₀, c⟩ := hg (K + L)
  refine ⟨C * L, mul_nonneg c₀ l₀, fun N => ?_⟩
  calc g N * f N ≤ (C * Real.exp (-(K + L) * N)) * (L * Real.exp (L * N)) :=
        mul_le_mul (c N) (l N) (h₀ N) (by positivity)
    _ = C * L * (Real.exp (-(K + L) * N) * Real.exp (L * N)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem Decay.add {g h : ℕ → ℝ} (hg : Decay g) (hh : Decay h) : Decay fun N => g N + h N :=
  fun K => by
    obtain ⟨C, c₀, c⟩ := hg K
    obtain ⟨D, d₀, d⟩ := hh K
    exact ⟨C + D, add_nonneg c₀ d₀, fun N => (add_le_add (c N) (d N)).trans (by rw [add_mul])⟩

theorem Decay.summable {g : ℕ → ℝ} (hg : Decay g) (h₀ : ∀ N, 0 ≤ g N) : Summable g := by
  obtain ⟨C, _, c⟩ := hg 1
  refine Summable.of_nonneg_of_le h₀ c (Summable.mul_left C ?_)
  have h : Summable fun N : ℕ => Real.exp (-1) ^ N :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by
      have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this)
  refine h.congr fun N => ?_
  rw [← Real.exp_nat_mul]
  ring_nf

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### Energy bound -/

theorem energy_lower (U v : X → ℝ) (hU : ∀ x, 0 < U x) (K : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ n : Config hard, K * number n - C ≤ energy U v n := by
  refine ⟨∑ x, (U x / 2 - v x + K) ^ 2 / (2 * U x), Finset.sum_nonneg fun x _ => ?_, fun n => ?_⟩
  · have := hU x
    positivity
  · rw [number, energy, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := hU x
    have e : U x / 2 * ((n.1 x : ℝ) * ((n.1 x : ℝ) - 1)) + v x * (n.1 x : ℝ) -
        (K * (n.1 x : ℝ) - (U x / 2 - v x + K) ^ 2 / (2 * U x)) =
        U x / 2 * ((n.1 x : ℝ) - (U x / 2 - v x + K) / U x) ^ 2 := by
      field_simp
      ring
    have p : 0 ≤ U x / 2 * ((n.1 x : ℝ) - (U x / 2 - v x + K) / U x) ^ 2 := by positivity
    linarith

/-! ### Row sums of a bond -/

theorem hop_symm (x y : X) (p q : Config hard) : hop x y p q = hop y x q p := by
  unfold hop cre
  exact tsum_congr fun r => mul_comm _ _

theorem norm_lowC (h : Bool) (n : ℕ) : ‖lowC h n‖ ≤ Real.sqrt n := by
  cases h
  · simp [lowC, abs_of_nonneg (Real.sqrt_nonneg _)]
  · by_cases e : n % 2 = 1
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      simpa [lowC, e] using Real.one_le_sqrt.mpr this
    · simp [lowC, e]

theorem norm_raiC (h : Bool) (n : ℕ) : ‖raiC h n‖ ≤ Real.sqrt (n + 1 : ℕ) := by
  cases h
  · simp only [raiC, Bool.false_eq_true, if_false, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), le_refl]
  · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    by_cases e : n % 2 = 0
    · simpa [raiC, e] using Real.one_le_sqrt.mpr this
    · simp [raiC, e]

theorem sum_point_le {ι : Type} [Fintype ι] {A : Type} (e : ι → A) (he : Function.Injective e)
    (f : ι → ℝ) (r : A) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, e i ≠ r → f i = 0) (h' : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ c := by
  classical
  by_cases hx : ∃ i, e i = r
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single i (fun j _ hj => h j fun hj' => hj (he (hj'.trans hi.symm)))
      fun hn => absurd (Finset.mem_univ i) hn]
    exact h' i
  · rw [Finset.sum_eq_zero fun i _ => h i fun hi => hx ⟨i, hi⟩]
    exact hc

theorem hop_row (x y : X) (N : ℕ) (p : Sector hard N) :
    ∑ q : Sector hard N, ‖hop x y p.1 q.1‖ ≤ N + 1 := by
  let r : Occ X := Function.update p.1.1 x (p.1.1 x - 1)
  refine sum_point_le (fun q : Sector hard N => q.1.1)
    (fun a b h => Subtype.ext (Subtype.ext h)) _ (Function.update r y (r y + 1)) (by positivity)
    (fun q hq => ?_) fun q => ?_
  · rw [hop_symm, hop_eq, ent_mul_low, rai, ent_loc, if_neg hq, mul_zero, norm_zero]
  · rw [hop_symm, hop_eq, ent_mul_low, rai, ent_loc, norm_mul]
    have h₁ := norm_lowC (hard x) (p.1.1 x)
    have h₂ : ‖(if q.1.1 = Function.update r y (r y + 1) then raiC (hard y) (r y) else 0 : ℂ)‖ ≤
        Real.sqrt (r y + 1 : ℕ) := by
      split_ifs
      · exact norm_raiC _ _
      · rw [norm_zero]; exact Real.sqrt_nonneg _
    have b₁ : (p.1.1 x : ℝ) ≤ N := by exact_mod_cast (le_number p.1 x).trans p.2.le
    have b₂ : (r y : ℝ) ≤ N := by
      have : r y ≤ p.1.1 y := by
        by_cases h : y = x
        · subst h; simp [r]
        · simp [r, Function.update_of_ne h]
      exact_mod_cast this.trans ((le_number p.1 y).trans p.2.le)
    have s₁ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (p.1.1 x))
    have s₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (r y + 1))
    have t₁ := Real.sqrt_nonneg (p.1.1 x : ℝ)
    have t₂ := Real.sqrt_nonneg ((r y + 1 : ℕ) : ℝ)
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) t₁).trans ?_
    push_cast at s₂ t₂ ⊢
    nlinarith [sq_nonneg (Real.sqrt (p.1.1 x : ℝ) - Real.sqrt ((r y : ℝ) + 1))]

theorem hop_self_zero {x y : X} (h : x ≠ y) (p : Config hard) : hop x y p p = 0 := by
  by_contra hne
  rw [hop_eq, ent_mul_low, ent_rai] at hne
  have h₁ := lowC_pos (left_ne_zero_of_mul hne)
  obtain ⟨h₂, h₃⟩ := low_support (right_ne_zero_of_mul hne)
  have h₄ := lowC_pos h₃
  have e := congrFun h₂ x
  rw [Function.update_of_ne h, Function.update_self] at e
  omega

/-! ### The one-copy generator -/

variable (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (β : ℝ)

def Dg (hard : X → Bool) (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  diagonal fun p => ((-β * energy U v p.1 : ℝ) : ℂ)
def Kg (hard : X → Bool) (N : ℕ) (u : X × X) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  ((β * w u.1 u.2 : ℝ) : ℂ) • block (hop u.1 u.2) N
def G1 (hard : X → Bool) (s : ℝ) (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  Dg U v β hard N + GibbsPath.phaseJet (Kg w β hard N) (fun u _ _ => a u.1 u.2) 0 s

theorem G1_eq (s : ℝ) (N : ℕ) : G1 w U v a β hard s N = (-β : ℂ) • block (ham w U v a s) N := by
  ext p q
  rw [G1, Matrix.add_apply, Matrix.smul_apply, Dg, Matrix.diagonal_apply, block, ham]
  simp only [GibbsPath.phaseJet, Kg, Matrix.smul_apply, block, smul_eq_mul, pow_zero, mul_one,
    Fintype.sum_prod_type, GibbsPath.phase]
  have h₁ : (if p = q then ((-β * energy U v p.1 : ℝ) : ℂ) else 0) =
      -β * (if p.1 = q.1 then (energy U v p.1 : ℂ) else 0) := by
    by_cases e : p = q
    · simp [e]
    · have e' : p.1 ≠ q.1 := fun h => e (Subtype.ext h)
      simp [e, e']
  rw [h₁, mul_add, add_comm, neg_mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring_nf

theorem G1_diag (hd : ∀ x, w x x = 0) (s : ℝ) (N : ℕ) (p : Sector hard N) :
    G1 w U v a β hard s N p p = ((-β * energy U v p.1 : ℝ) : ℂ) := by
  rw [G1, Matrix.add_apply, Dg, Matrix.diagonal_apply_eq]
  have : GibbsPath.phaseJet (Kg w β hard N) (fun u _ _ => a u.1 u.2) 0 s p p = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h : u.1 = u.2
    · simp [Kg, h, hd]
    · simp [Kg, block, hop_self_zero h]
  rw [this, add_zero]

theorem G1_rows (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0) (s : ℝ) (N : ℕ)
    (p : Sector hard N) : (G1 w U v a β hard s N p p).re +
      ∑ q ∈ Finset.univ.erase p, ‖G1 w U v a β hard s N p q‖ ≤
      -β * energy U v p.1 + β * (∑ x, ∑ y, w x y) * (N + 1) := by
  rw [G1_diag w U v a β hd, Complex.ofReal_re]
  have h (q : Sector hard N) (hq : q ∈ Finset.univ.erase p) : ‖G1 w U v a β hard s N p q‖ ≤
      ∑ u : X × X, β * w u.1 u.2 * ‖hop u.1 u.2 p.1 q.1‖ := by
    rw [G1, Matrix.add_apply, Dg, Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hq).symm,
      zero_add]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [pow_zero, mul_one, norm_mul, GibbsPath.phase, Complex.norm_exp_ofReal_mul_I, mul_one, Kg,
      Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hb (hw _ _))]
    rfl
  have h₂ : ∑ q ∈ Finset.univ.erase p, ‖G1 w U v a β hard s N p q‖ ≤
      ∑ u : X × X, β * w u.1 u.2 * (N + 1) := by
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb (hw _ _))
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => norm_nonneg _).trans (hop_row u.1 u.2 N p)
  have h₃ : ∑ u : X × X, β * w u.1 u.2 * ((N : ℝ) + 1) = β * (∑ x, ∑ y, w x y) * (N + 1) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Fintype.sum_prod_type]
  linarith

/-- One bound serves every phase and every sector. -/
theorem G1_bound (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0) (hU : ∀ x, 0 < U x)
    (K : ℝ) : ∃ C, ∀ (a : X → X → ℝ) (s : ℝ) (N : ℕ) (p : Sector hard N),
      (G1 w U v a β hard s N p p).re + ∑ q ∈ Finset.univ.erase p, ‖G1 w U v a β hard s N p q‖ ≤
        C - K * N := by
  let W := ∑ x, ∑ y, w x y
  obtain ⟨C, _, hC⟩ := energy_lower (hard := hard) U v hU (W + K / β)
  refine ⟨β * C + β * W, fun a s N p => (G1_rows w U v a β hb.le hw hd s N p).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (hC p.1) hb.le
  rw [p.2] at h
  have e : β * (K / β) = K := mul_div_cancel₀ K hb.ne'
  have e' : β * ((W + K / β) * N - C) = β * W * N + K * N - β * C := by
    calc _ = β * W * N + β * (K / β) * N - β * C := by ring
      _ = _ := by rw [e]
  rw [e'] at h
  change _ + β * W * (N + 1) ≤ _
  linarith

theorem G1_diag_im (hd : ∀ x, w x x = 0) (s : ℝ) (N : ℕ) (p : Sector hard N) :
    (G1 w U v a β hard s N p p).im = 0 := by
  rw [G1_diag w U v a β hd, Complex.ofReal_im]

/-! ### Growth of blocks -/

theorem nat_le_exp (N : ℕ) : (N : ℝ) + 1 ≤ Real.exp N := by
  linarith [Real.add_one_le_exp (N : ℝ)]

theorem card_EB : EB fun N => (Fintype.card (Sector hard N) : ℝ) := by
  refine EB.of (A := 1) (B := Fintype.card X) fun N => ?_
  have h : Fintype.card (Sector hard N) ≤ (N + 1) ^ Fintype.card X := by
    have := Fintype.card_le_of_injective (fun (n : Sector hard N) (x : X) =>
      (⟨n.1.1 x, Nat.lt_succ_of_le ((le_number n.1 x).trans n.2.le)⟩ : Fin (N + 1))) (by
        intro p q h
        apply Subtype.ext
        apply Subtype.ext
        funext x
        exact congrArg Fin.val (congrFun h x))
    simpa using this
  calc (Fintype.card (Sector hard N) : ℝ) ≤ ((N : ℝ) + 1) ^ Fintype.card X := by exact_mod_cast h
    _ ≤ Real.exp N ^ Fintype.card X := by gcongr; exact nat_le_exp N
    _ = _ := by rw [one_mul, ← Real.exp_nat_mul]

theorem norm_le_card {m n : Type} [Fintype m] [Fintype n] {T : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p q, ‖T p q‖ ≤ c) : ‖T‖ ≤ Fintype.card n * c := by
  rw [Matrix.linfty_opNorm_def, ← Real.coe_toNNReal (Fintype.card n * c) (by positivity),
    NNReal.coe_le_coe]
  refine Finset.sup_le fun p _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  push_cast
  simpa using Finset.sum_le_card_nsmul _ _ _ fun q (_ : q ∈ Finset.univ) => h p q

theorem norm_entry_le {m n : Type} [Fintype m] [Fintype n] (T : Matrix m n ℂ) (p : m) (q : n) :
    ‖T p q‖ ≤ ‖T‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h₁ : ‖T p q‖₊ ≤ ∑ r, ‖T p r‖₊ :=
    Finset.single_le_sum (f := fun r => ‖T p r‖₊) (fun _ _ => by positivity) (Finset.mem_univ q)
  have h₂ : ∑ r, ‖T p r‖₊ ≤ Finset.univ.sup fun p => ∑ r, ‖T p r‖₊ :=
    Finset.le_sup (f := fun p => ∑ r, ‖T p r‖₊) (Finset.mem_univ p)
  exact_mod_cast h₁.trans h₂

/-- A kernel whose entries grow at most exponentially with the particle number. -/
def Mild (T : Config hard → Config hard → ℂ) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ p q, ‖T p q‖ ≤ K * Real.exp (K * number q)

theorem Mild.block {T : Config hard → Config hard → ℂ} (h : Mild T) : EB fun N => ‖block T N‖ := by
  obtain ⟨K, k₀, k⟩ := h
  refine ((card_EB (hard := hard)).mul (g := fun N => K * Real.exp (K * N)) (EB.of (A := K) (B := K) fun N => le_rfl)
    fun N => by positivity).mono fun N => ?_
  exact norm_le_card (by positivity) fun p q => (k p.1 q.1).trans (by rw [q.2])

end Bec.Soft

#print axioms Bec.Soft.G1_bound
#print axioms Bec.Soft.Mild.block
