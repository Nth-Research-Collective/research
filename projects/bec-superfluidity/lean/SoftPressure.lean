import SoftMoment

/-! A trace inequality, an upper bound for the partition trace, and a uniform second moment. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

/-! ### Convexity of the trace exponential -/

section Klein

variable {n : Type} [Fintype n] [DecidableEq n] {A B C : Matrix n n ℂ}

open Cooling

theorem eig_back (hC : C.IsHermitian) {T : Matrix n n ℂ} {d : n → ℝ}
    (h : eig hC T = diagonal fun j => (d j : ℂ)) (i : n) :
    (T i i).re = ∑ j, Complex.normSq ((hC.eigenvectorUnitary : Matrix n n ℂ) i j) * d j := by
  set V := (hC.eigenvectorUnitary : Matrix n n ℂ) with hV
  have h₁ : V * star V = 1 := Unitary.coe_mul_star_self _
  have h₂ : T = V * eig hC T * star V := by
    rw [eig_apply, Unitary.conjStarAlgAut_star_apply]
    calc T = (V * star V) * T * (V * star V) := by rw [h₁, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]; rfl
  rw [h₂, h, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, mul_right_comm, Complex.re_mul_ofReal]
  congr 1
  change (_ * (starRingEnd ℂ) _).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

theorem exp_diag_le (hC : C.IsHermitian) (i : n) :
    Real.exp (C i i).re ≤ (NormedSpace.exp C i i).re := by
  have h₁ := eig_back hC (T := 1) (d := fun _ => 1) (by
    rw [map_one]; ext p q; by_cases h : p = q <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]) i
  have h₂ := eig_back hC (eig_self hC) i
  have h₃ := eig_back hC (T := NormedSpace.exp C) (d := fun j => Real.exp (hC.eigenvalues j)) (by
    rw [eig_exp, eig_self, exp_real_diagonal]) i
  rw [Matrix.one_apply_eq, Complex.one_re] at h₁
  simp only [mul_one] at h₁
  set p : n → ℝ := fun j => Complex.normSq ((hC.eigenvectorUnitary : Matrix n n ℂ) i j)
  set c := (C i i).re
  rw [h₃]
  have h₄ (j : n) : p j * (Real.exp c * (1 + (hC.eigenvalues j - c))) ≤
      p j * Real.exp (hC.eigenvalues j) := by
    refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
    have := Real.add_one_le_exp (hC.eigenvalues j - c)
    calc _ ≤ Real.exp c * Real.exp (hC.eigenvalues j - c) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => h₄ j)
  have e : ∑ j, p j * (Real.exp c * (1 + (hC.eigenvalues j - c))) =
      Real.exp c * ((1 - c) * ∑ j, p j + ∑ j, p j * hC.eigenvalues j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, ← h₁, ← h₂]
  ring

/-- The trace exponential lies above its tangent. -/
theorem klein (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (trace (NormedSpace.exp A)).re + (trace (NormedSpace.exp A * (B - A))).re ≤
      (trace (NormedSpace.exp B)).re := by
  have hC : (eig hA B).IsHermitian := by rw [Matrix.IsHermitian, ← eig_star, hB.eq]
  have h₁ : (trace (NormedSpace.exp B)).re = ∑ i, (NormedSpace.exp (eig hA B) i i).re := by
    rw [← eig_trace hA, eig_exp, trace, Complex.re_sum]
    rfl
  have h₂ (T : Matrix n n ℂ) : (trace (NormedSpace.exp A * T)).re =
      ∑ i, Real.exp (hA.eigenvalues i) * (eig hA T i i).re := by
    rw [← eig_trace hA, map_mul, eig_exp, eig_self, exp_real_diagonal, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
  have h₃ := h₂ 1
  rw [Matrix.mul_one] at h₃
  rw [h₁, h₂, h₃, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (exp_diag_le hC i)
  have := Real.add_one_le_exp ((eig hA B i i).re - hA.eigenvalues i)
  rw [map_one, Matrix.one_apply_eq, Complex.one_re, mul_one, map_sub, Matrix.sub_apply, Complex.sub_re,
    eig_self, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  calc _ = Real.exp (hA.eigenvalues i) * ((eig hA B i i).re - hA.eigenvalues i + 1) := by ring
    _ ≤ Real.exp (hA.eigenvalues i) * Real.exp ((eig hA B i i).re - hA.eigenvalues i) :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Klein

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

/-! ### Upper bound for one sector -/

theorem block_T0_eq (N : ℕ) : block (hard := hard) (T0 w U v β) N =
    (β : ℂ) • (∑ x, ∑ y, (w x y : ℂ) • block (hop x y) N) +
      diagonal fun p : Sector hard N => ((-(β * energy U v p.1) : ℝ) : ℂ) := by
  ext p q
  rw [block, T0, ham, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, block, smul_eq_mul, zero_mul, mul_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one]
  by_cases h : p = q
  · rw [if_pos h, if_pos (congrArg Subtype.val h)]
    push_cast
    ring
  · rw [if_neg h, if_neg fun e => h (Subtype.ext e)]
    ring

/-- The hopping is at most `κ` times the particle number. -/
theorem hop_le (h : Sys w U β) {κ : ℝ} (hκ : ∀ x, ∑ y, w x y ≤ κ) (N : ℕ) :
    ∑ x, ∑ y, w x y * gs hard w U v β x y N ≤ κ * (N * zs hard w U v β N) := by
  have hg (x : X) := gs_nonneg (hard := hard) (v := v) h x x N
  have h₁ : ∑ x, ∑ y, w x y * gs hard w U v β x y N ≤
      ∑ x, ∑ y, (w x y * gs hard w U v β x x N / 2 + w x y * gs hard w U v β y y N / 2) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (gs_le (hard := hard) (v := v) h x y N) (h.hw x y)
    linarith
  refine h₁.trans ?_
  simp only [Finset.sum_add_distrib]
  have h₂ : ∑ x, ∑ y, w x y * gs hard w U v β y y N / 2 = ∑ x, ∑ y, w x y * gs hard w U v β x x N / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h.hs]
  rw [h₂, ← Finset.sum_add_distrib, ← gs_total, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_div, ← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right (hκ x) (hg x)
  linarith

omit [DecidableEq X] [Fintype X] in
theorem tr_split {n : Type} [Fintype n] [DecidableEq n] (E S : Matrix n n ℂ) (a b : ℝ) :
    (trace (E * ((a : ℂ) • 1 - (b : ℂ) • S))).re = a * (trace E).re - b * (trace (E * S)).re := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, trace_sub, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

variable (hard U v β) in
/-- The diagonal comparison matrix. -/
def cmp (κ : ℝ) (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  diagonal fun p => ((β * (κ * N - energy U v p.1) : ℝ) : ℂ)

theorem cmp_herm (κ : ℝ) (N : ℕ) : (cmp hard U v β κ N).IsHermitian := by
  rw [Matrix.IsHermitian, cmp, diagonal_conjTranspose]
  congr 1
  funext p
  exact Complex.conj_ofReal _

variable (w) in
def hopM (hard : X → Bool) (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  ∑ x, ∑ y, (w x y : ℂ) • block (hop x y) N

theorem cmp_sub (κ : ℝ) (N : ℕ) : cmp hard U v β κ N - block (T0 w U v β) N =
    ((β * κ * N : ℝ) : ℂ) • 1 - (β : ℂ) • hopM w hard N := by
  rw [block_T0_eq, cmp, hopM]
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs
  · push_cast; ring
  · ring

theorem hopM_trace {N : ℕ} (E : Matrix (Sector hard N) (Sector hard N) ℂ) :
    (trace (E * hopM w hard N)).re = ∑ x, ∑ y, w x y * (trace (E * block (hop x y) N)).re := by
  rw [hopM, Finset.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem cmp_trace (κ : ℝ) (N : ℕ) : (trace (NormedSpace.exp (cmp hard U v β κ N))).re =
    ∑ p : Sector hard N, Real.exp (β * (κ * N - energy U v p.1)) := by
  rw [cmp, Cooling.exp_real_diagonal, trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun p _ => Complex.ofReal_re _

theorem zs_le (h : Sys w U β) {κ : ℝ} (hκ : ∀ x, ∑ y, w x y ≤ κ) (N : ℕ) :
    zs hard w U v β N ≤ ∑ p : Sector hard N, Real.exp (β * (κ * N - energy U v p.1)) := by
  have hk := klein (T0_herm (hard := hard) (v := v) h N) (cmp_herm (hard := hard) (U := U) (v := v)
    (β := β) κ N)
  have h₁ := tr_split (eK w U v β hard N) (hopM w hard N) (β * κ * N) β
  rw [← cmp_sub (U := U) (v := v), hopM_trace] at h₁
  rw [cmp_trace] at hk
  have h₂ := mul_le_mul_of_nonneg_left (hop_le (hard := hard) (v := v) h hκ N) h.hb.le
  change (trace (eK w U v β hard N)).re + (trace (eK w U v β hard N * _)).re ≤ _ at hk
  rw [h₁] at hk
  unfold zs gs at *
  linarith

/-! ### Upper bound for the partition trace -/

theorem partial_le (N : ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {S : ℝ}
    (hS : ∀ K, ∑ k ∈ Finset.range K, f k ≤ S) :
    ∑ M ∈ Finset.range N, ∑ p : Sector hard M, ∏ x, f (p.1.1 x) ≤ S ^ Fintype.card X := by
  have h₁ : ∏ _x : X, ∑ k ∈ Finset.range N, f k =
      ∑ n ∈ Fintype.piFinset fun _ : X => Finset.range N, ∏ x, f (n x) :=
    Finset.prod_univ_sum _ _
  have h₂ : ∏ _x : X, ∑ k ∈ Finset.range N, f k ≤ S ^ Fintype.card X := by
    rw [Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hf k) (hS N) _
  refine le_trans ?_ (h₁.symm.le.trans h₂)
  rw [Finset.sum_sigma']
  let g : (Σ M : ℕ, Sector hard M) → X → ℕ := fun z => z.2.1.1
  have hg : Set.InjOn g ((Finset.range N).sigma fun M => (Finset.univ : Finset (Sector hard M))) := by
    rintro ⟨M, p⟩ _ ⟨M', p'⟩ _ e
    have e' : p.1 = p'.1 := Subtype.ext e
    have hM : M = M' := by rw [← p.2, ← p'.2, e']
    subst hM
    rw [Subtype.ext e']
  rw [← Finset.sum_image (g := g) (f := fun n : X → ℕ => ∏ x, f (n x)) hg]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ =>
    Finset.prod_nonneg fun x _ => hf _
  obtain ⟨⟨M, p⟩, hz, rfl⟩ := Finset.mem_image.mp hn
  rw [Fintype.mem_piFinset]
  intro x
  have h₃ : M < N := Finset.mem_range.mp (Finset.mem_sigma.mp hz).1
  have h₄ := le_number p.1 x
  rw [p.2] at h₄
  exact Finset.mem_range.mpr (h₄.trans_lt h₃)

/-- A product bound for the partition trace. -/
theorem Zp_le (h : Sys w U β) {κ c a : ℝ} (hκ : ∀ x, ∑ y, w x y ≤ κ)
    (hc : ∀ x (k : ℕ), (κ - v x) * k - U x / 2 * ((k : ℝ) * (k - 1)) ≤ c - a * k)
    (ha : Real.log 2 ≤ β * a) :
    Zp hard w U v β ≤ (2 * Real.exp (β * c)) ^ Fintype.card X := by
  let f : ℕ → ℝ := fun k => Real.exp (β * (c - a * k))
  have hq : Real.exp (-(β * a)) ≤ 1 / 2 := by
    calc _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hf (k : ℕ) : f k ≤ Real.exp (β * c) * (1 / 2) ^ k := by
    have : f k = Real.exp (β * c) * Real.exp (-(β * a)) ^ k := by
      change Real.exp _ = _
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hq k) (Real.exp_pos _).le
  have hS (K : ℕ) : ∑ k ∈ Finset.range K, f k ≤ 2 * Real.exp (β * c) := by
    refine (Finset.sum_le_sum fun k _ => hf k).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hg := summable_geometric_two
    exact (hg.sum_le_tsum _ fun k _ => by positivity).trans tsum_geometric_two.le
  have hz := zs_hasSum (hard := hard) (v := v) h
  refine le_of_tendsto' hz.tendsto_sum_nat fun K => ?_
  refine le_trans (Finset.sum_le_sum fun N _ => ?_) (partial_le (hard := hard) K
    (fun k => (Real.exp_pos _).le) hS)
  refine (zs_le h hκ N).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ h.hb.le
  have hN : ((∑ x, p.1.1 x : ℕ) : ℝ) = N := by exact_mod_cast p.2
  rw [energy, ← hN]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hc x (p.1.1 x)
  linarith

/-- The vacuum bounds the partition trace below. -/
theorem one_le_Zp (h : Sys w U β) : 1 ≤ Zp hard w U v β := by
  refine le_trans ?_ ((zs_hasSum (hard := hard) (v := v) h).summable.sum_le_tsum {0}
    fun N _ => zs_nonneg h N) |>.trans (zs_hasSum h).tsum_eq.le
  rw [Finset.sum_singleton]
  have hs (p : Sector hard 0) (x : X) : p.1.1 x = 0 :=
    Nat.le_zero.mp ((le_number p.1 x).trans p.2.le)
  have hT : block (hard := hard) (T0 w U v β) 0 = 0 := by
    ext p q
    have hh (x y : X) : hop x y p.1 q.1 = 0 := by
      have : hop x y p.1 q.1 = (blk hard 0 0 (rai hard x * low hard y)) p q := by
        have := congrFun (congrFun (congrArg (fun S => block S 0) (hop_word (hard := hard) x y)) p) q
        exact this
      rw [this]
      by_contra hne
      obtain ⟨r, _, h₂⟩ := exists_mid hne
      have h₃ := (Sh1.low y r q.1.1 q.1.2 h₂).2
      have : num q.1.1 = 0 := q.2
      omega
    have he : energy U v p.1 = 0 := Finset.sum_eq_zero fun x _ => by rw [hs p x]; simp
    rw [block, T0, ham]
    simp [hh, he]
  let p₀ : Sector hard 0 := ⟨⟨fun _ => 0, fun _ _ => Nat.zero_le 1⟩, Finset.sum_const_zero⟩
  rw [zs, eK, hT, NormedSpace.exp_zero, trace_one, Complex.natCast_re]
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨p₀⟩

/-! ### Trial states at half the repulsion -/

/-- The mean repulsion is at most the change of the free energy at half the repulsion. -/
theorem half_repulsion (h : Sys w U β) :
    β * ∑ x, U x / 4 * (xp hard w U v β (nu hard x * nu hard x) - xp hard w U v β (nu hard x)) ≤
      Real.log (Zp hard w (fun x => U x / 2) v β) - Real.log (Zp hard w U v β) := by
  have h' : Sys w (fun x => U x / 2) β := ⟨h.hb, fun x => half_pos (h.hU x), h.hw, h.hs, h.hd⟩
  have hz := Zp_pos (hard := hard) (v := v) h
  have hz' := Zp_pos (hard := hard) (v := v) h'
  set R := ∑ x, U x / 4 * (xp hard w U v β (nu hard x * nu hard x) - xp hard w U v β (nu hard x))
  let O : Op1 X := ∑ x, ((U x / 4 : ℝ) : ℂ) • (nu hard x * nu hard x + ((-1 : ℝ) : ℂ) • nu hard x)
  have b₁ (x : X) : EntB (nu hard x * nu hard x) := (EntB.nu x).hop x x
  have b₂ (x : X) : EntB (nu hard x * nu hard x + ((-1 : ℝ) : ℂ) • nu hard x) :=
    (b₁ x).add ((EntB.nu x).smul _)
  have bO : EntB O := EntB.sum _ fun x => (b₂ x).smul _
  have hO : (ev hard w U v β O).re = Zp hard w U v β * R := by
    rw [ev_sum h _ fun x => (b₂ x).smul _, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ev_smul h (b₂ x), Complex.re_ofReal_mul, ev_add h (b₁ x) ((EntB.nu x).smul _),
      ev_smul h (EntB.nu x), Complex.add_re, Complex.re_ofReal_mul, xp, xp]
    field_simp
    ring
  have key (N : ℕ) : zs hard w U v β N * (1 - β * R) +
      β * (trace (eK w U v β hard N * blk hard N N O)).re ≤
      Real.exp (-(β * R)) * zs hard w (fun x => U x / 2) v β N := by
    have hB : (block (hard := hard) (T0 w (fun x => U x / 2) v β) N +
        ((-(β * R) : ℝ) : ℂ) • 1).IsHermitian := by
      refine (T0_herm h' N).add ?_
      rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
      congr 1
      exact Complex.conj_ofReal _
    have hk := klein (T0_herm (hard := hard) (v := v) h N) hB
    have e₁ : block (hard := hard) (T0 w (fun x => U x / 2) v β) N + ((-(β * R) : ℝ) : ℂ) • 1 -
        block (T0 w U v β) N = ((-(β * R) : ℝ) : ℂ) • 1 + (β : ℂ) • blk hard N N O := by
      have e₂ : blk hard N N O = diagonal fun p : Sector hard N =>
          ((energy U v p.1 - energy (fun x => U x / 2) v p.1 : ℝ) : ℂ) := by
        ext p q
        rw [Matrix.diagonal_apply, blk]
        have hsum : ent O p.1.1 q.1.1 = ∑ x, ent (((U x / 4 : ℝ) : ℂ) • (nu hard x * nu hard x +
            ((-1 : ℝ) : ℂ) • nu hard x)) p.1.1 q.1.1 := ent_sum _ _ _ _
        have hnn (x : X) : ent (nu hard x * nu hard x) p.1.1 q.1.1 =
            if p.1.1 = q.1.1 then ((q.1.1 x : ℕ) : ℂ) * ((q.1.1 x : ℕ) : ℂ) else 0 := by
          have := congrFun (congrFun (blk_mul (hard := hard) (K := N) (N := N) (N' := N) (nu hard x)
            (Sh1.nu' x) rfl) p) q
          rw [Matrix.mul_apply] at this
          change _ = ent (nu hard x * nu hard x) p.1.1 q.1.1 at this
          rw [← this, Finset.sum_eq_single q]
          · simp only [blk, ent_nu_ok q.1.2, if_true, ite_mul, zero_mul]
          · intro r _ hr
            have : r.1.1 ≠ q.1.1 := fun e => hr (Subtype.ext (Subtype.ext e))
            simp [blk, ent_nu_ok q.1.2, this]
          · intro hn
            exact absurd (Finset.mem_univ _) hn
        rw [hsum]
        simp only [ent_smul, ent_add, hnn, ent_nu_ok q.1.2]
        by_cases e : p = q
        · subst e
          simp only [if_true]
          rw [energy, energy, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          push_cast
          ring
        · have : p.1.1 ≠ q.1.1 := fun e' => e (Subtype.ext (Subtype.ext e'))
          simp [e, this]
      rw [block_T0_eq, block_T0_eq, e₂]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      split_ifs
      · push_cast; ring
      · ring
    rw [e₁, exp_shift, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hk
    refine le_trans (le_of_eq ?_) hk
    rw [zs, eK]
    ring
  have hs := hasSum_le key (((zs_hasSum (hard := hard) (v := v) h).mul_right (1 - β * R)).add
    ((Complex.hasSum_re (ev_hasSum (hard := hard) (v := v) h bO)).mul_left β))
    ((zs_hasSum (hard := hard) (v := v) h').mul_left _)
  rw [hO] at hs
  have h₁ : Real.exp (β * R) * Zp hard w U v β ≤ Zp hard w (fun x => U x / 2) v β := by
    have h₂ : Zp hard w U v β ≤ Real.exp (-(β * R)) * Zp hard w (fun x => U x / 2) v β := by linarith
    calc _ ≤ Real.exp (β * R) * (Real.exp (-(β * R)) * Zp hard w (fun x => U x / 2) v β) :=
          mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp] at h₂
  linarith

end Bec.Soft

#print axioms Bec.Soft.klein
#print axioms Bec.Soft.Zp_le
#print axioms Bec.Soft.one_le_Zp
#print axioms Bec.Soft.half_repulsion
