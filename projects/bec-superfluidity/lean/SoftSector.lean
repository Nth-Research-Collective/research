import SoftWords
import SoftPerm

/-! Traces in one sector of fixed particle number, and the correlation weighted by the number. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

/-! ### Positive forms -/

theorem trace_exp_psd {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (D : Matrix m n ℂ) : 0 ≤ (trace (NormedSpace.exp A * (Dᴴ * D))).re := by
  have half : NormedSpace.exp A =
      NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    have h₁ := NormedSpace.exp_add_of_commute (Commute.refl ((1 / 2 : ℝ) • A))
    rw [← add_smul, add_halves, one_smul] at h₁
    exact h₁
  have herm : (NormedSpace.exp ((1 / 2 : ℝ) • A))ᴴ = NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hA.eq]
    simp
  have e : trace (NormedSpace.exp A * (Dᴴ * D)) =
      trace ((D * NormedSpace.exp ((1 / 2 : ℝ) • A)) * (D * NormedSpace.exp ((1 / 2 : ℝ) • A))ᴴ) := by
    rw [conjTranspose_mul, herm, half]
    rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e, trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [conjTranspose_apply]
  exact (Complex.le_def.mp (mul_star_self_nonneg (_ : ℂ))).1

/-! ### Blocks between sectors of one copy -/

variable (hard) in
def blk (N N' : ℕ) (T : Op1 X) : Matrix (Sector hard N) (Sector hard N') ℂ :=
  fun p q => ent T p.1.1 q.1.1

theorem blk_word (N : ℕ) (T : Op1 X) : block (word hard T) N = blk hard N N T := rfl

theorem blk_mul {K N N' : ℕ} (S : Op1 X) {T : Op1 X} {k k' : ℕ} (hT : Sh1 hard T k k')
    (h : N + k = N' + k') : blk hard K N S * blk hard N N' T = blk hard K N' (S * T) := by
  ext p q
  rw [Matrix.mul_apply, blk, ent_mul]
  have inj : Function.Injective fun r : Sector hard N => r.1.1 := fun a b h =>
    Subtype.ext (Subtype.ext h)
  let f : Occ X → ℂ := fun r => ent S p.1.1 r * ent T r q.1.1
  let e : Finset (Occ X) := Finset.univ.image fun r : Sector hard N => r.1.1
  have h₁ : ∑ r : Sector hard N, f r.1.1 = ∑ r ∈ e, f r :=
    (Finset.sum_image fun _ _ _ _ hr => inj hr).symm
  have h₂ : ∑ r ∈ (act T q.1.1).support, f r = ∑ r ∈ e, f r := by
    refine Finset.sum_subset (fun r hr => ?_) fun r _ hr => ?_
    · have hr' : ent T r q.1.1 ≠ 0 := Finsupp.mem_support_iff.mp hr
      obtain ⟨hg, hn⟩ := hT r q.1.1 q.1.2 hr'
      have hq : num q.1.1 = N' := q.2
      exact Finset.mem_image.mpr ⟨⟨⟨r, hg⟩, by change num r = N; omega⟩, Finset.mem_univ _, rfl⟩
    · have hr' : ent T r q.1.1 = 0 := Finsupp.notMem_support_iff.mp hr
      simp [f, hr']
  exact h₁.trans h₂.symm

theorem blk_star {S T : Op1 X} (h : ∀ p q, ent S p q = star (ent T q p)) (N N' : ℕ) :
    (blk hard N' N T)ᴴ = blk hard N N' S := by
  ext p q
  exact (h _ _).symm

theorem ent_nu_ok {x : X} {p q : Occ X} (hq : ok hard q) :
    ent (nu hard x) p q = if p = q then ((q x : ℕ) : ℂ) else 0 := by
  rw [ent_nu]
  refine if_congr Iff.rfl ?_ rfl
  split_ifs with hx h
  · have := hq x hx
    have : q x = 1 := by omega
    simp [this]
  · have := hq x hx
    have : q x = 0 := by omega
    simp [this]
  · rfl

/-- The number operator is the particle number on a sector. -/
theorem sum_nu (N : ℕ) : ∑ x, blk hard N N (nu hard x) = (N : ℂ) • 1 := by
  ext p q
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [blk, ent_nu_ok q.1.2]
  by_cases h : p = q
  · subst h
    have : ∑ x, p.1.1 x = N := p.2
    simp only [if_true, mul_one]
    exact_mod_cast this
  · have h' : p.1.1 ≠ q.1.1 := fun e => h (Subtype.ext (Subtype.ext e))
    simp [h, h']

/-! ### Sector weights -/

variable (hard w U v β) in
/-- The partition trace of one sector. -/
def zs (N : ℕ) : ℝ := (trace (eK w U v β hard N)).re
variable (hard w U v β) in
/-- The correlation trace of one sector. -/
def gs (x y : X) (N : ℕ) : ℝ := (trace (eK w U v β hard N * block (hop x y) N)).re

theorem T0_herm (h : Sys w U β) (N : ℕ) : (block (hard := hard) (T0 w U v β) N).IsHermitian := by
  have := G1_herm (hard := hard) (v := v) (a := fun _ _ => 0) h (fun _ _ => by simp) 0 N
  rwa [← block_T0] at this

theorem zs_nonneg (h : Sys w U β) (N : ℕ) : 0 ≤ zs hard w U v β N :=
  (Complex.le_def.mp (eK_nn h N).trace).1

theorem gs_nonneg (h : Sys w U β) (x y : X) (N : ℕ) : 0 ≤ gs hard w U v β x y N :=
  (tt_real h (mild_hop x y) (hop_nonneg x y)).2.1 N

theorem zs_hasSum (h : Sys w U β) : HasSum (zs hard w U v β) (Zp hard w U v β) := by
  have := Complex.hasSum_re (ev_hasSum (hard := hard) (v := v) h EntB.one)
  rw [ev_one h, Complex.ofReal_re] at this
  refine this.congr_fun fun N => ?_
  rw [← del_eq, block_del, Matrix.mul_one]
  rfl

theorem gs_hasSum (h : Sys w U β) (x y : X) :
    HasSum (gs hard w U v β x y) (Zp hard w U v β * corr hard w U v β x y) := by
  have := Complex.hasSum_re (tt_hasSum (hard := hard) (v := v) h (mild_hop x y))
  rwa [tt_hop h, Complex.ofReal_re] at this

theorem gs_symm (h : Sys w U β) (x y : X) (N : ℕ) :
    gs hard w U v β x y N = gs hard w U v β y x N := by
  have := trace_transpose_swap (hard := hard) (v := v) h N (block (hop x y) N)
  rw [hop_transpose'] at this
  exact congrArg Complex.re this.symm

theorem gs_total (N : ℕ) : ∑ x, gs hard w U v β x x N = N * zs hard w U v β N := by
  have h (x : X) : gs hard w U v β x x N = (trace (eK w U v β hard N * blk hard N N (nu hard x))).re := by
    rw [gs, hop_word]
    rfl
  simp only [h]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, sum_nu, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, smul_eq_mul, zs]
  simp

/-- The off-diagonal correlation is at most the mean of the two densities. -/
theorem gs_le (h : Sys w U β) (x y : X) (N : ℕ) :
    2 * gs hard w U v β x y N ≤ gs hard w U v β x x N + gs hard w U v β y y N := by
  rcases N with - | N
  · have hz (x y : X) : gs hard w U v β x y 0 = 0 := by
      have : block (hop (hard := hard) x y) 0 = 0 := by
        ext p q
        rw [hop_word]
        by_contra hne
        obtain ⟨r, _, h₂⟩ := exists_mid hne
        have h₃ := (Sh1.low y r q.1.1 q.1.2 h₂).2
        have : num q.1.1 = 0 := q.2
        omega
      rw [gs, this, Matrix.mul_zero, trace_zero, Complex.zero_re]
    simp [hz]
  · have hp := trace_exp_psd (T0_herm (hard := hard) (v := v) h (N + 1))
      (blk hard N (N + 1) (low hard x - low hard y))
    have hs : (blk hard N (N + 1) (low hard x - low hard y))ᴴ =
        blk hard (N + 1) N (rai hard x - rai hard y) :=
      blk_star (fun p q => by rw [ent_sub, ent_sub, star_sub, star_rai, star_rai]) _ _
    rw [hs, blk_mul _ ((Sh1.low x).sub (Sh1.low y)) (N := N) (N' := N + 1) (by omega)] at hp
    have e : blk hard (N + 1) (N + 1) ((rai hard x - rai hard y) * (low hard x - low hard y)) =
        block (hop x x) (N + 1) - block (hop x y) (N + 1) - block (hop y x) (N + 1) +
          block (hop y y) (N + 1) := by
      rw [sub_mul, mul_sub, mul_sub]
      ext p q
      simp only [blk, ent_sub, Matrix.add_apply, Matrix.sub_apply, block, hop_eq]
      ring
    rw [e, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, trace_add, trace_sub, trace_sub,
      Complex.add_re, Complex.sub_re, Complex.sub_re] at hp
    have hy := gs_symm (hard := hard) (v := v) h y x (N + 1)
    unfold gs at hy ⊢
    unfold eK at hy ⊢
    linarith

/-! ### The correlation weighted by the particle number -/

variable (hard w U v β) in
/-- `⟨b_x† b_y N⟩`. -/
def corrN (x y : X) : ℝ := (∑' N : ℕ, (N : ℝ) * gs hard w U v β x y N) / Zp hard w U v β

theorem word_nu_sum (x y : X) (N : ℕ) :
    ∑ u, blk hard N N (rai hard x * low hard y * nu hard u) = (N : ℂ) • block (hop x y) N := by
  have h (u : X) : blk hard N N (rai hard x * low hard y * nu hard u) =
      block (hop x y) N * blk hard N N (nu hard u) := by
    rw [hop_word, blk_word, blk_mul _ (Sh1.nu' u) (N := N) (by omega)]
  simp only [h]
  rw [← Finset.mul_sum, sum_nu, Matrix.mul_smul, Matrix.mul_one]

theorem corrN_hasSum (h : Sys w U β) (x y : X) :
    HasSum (fun N : ℕ => (N : ℝ) * gs hard w U v β x y N)
      (Zp hard w U v β * ∑ u, corr3 hard w U v β x y u) := by
  have hb (u : X) : EntB (rai hard x * low hard y * nu hard u) := (EntB.rl x y).hop u u
  have hs := hasSum_sum (s := Finset.univ) fun u _ => Complex.hasSum_re
    (ev_hasSum (hard := hard) (v := v) h (hb u))
  have e : ∑ u, (ev hard w U v β (rai hard x * low hard y * nu hard u)).re =
      Zp hard w U v β * ∑ u, corr3 hard w U v β x y u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [corr3, mul_div_cancel₀ _ (Zp_pos h).ne']
  rw [e] at hs
  refine hs.congr_fun fun N => ?_
  have h₁ : ∑ u, trace (eK w U v β hard N * blk hard N N (rai hard x * low hard y * nu hard u)) =
      (N : ℂ) * trace (eK w U v β hard N * block (hop x y) N) := by
    rw [← trace_sum, ← Finset.mul_sum, word_nu_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have h₂ := congrArg Complex.re h₁
  rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h₂
  exact h₂.symm

theorem corrN_eq (h : Sys w U β) (x y : X) :
    corrN hard w U v β x y = ∑ u, corr3 hard w U v β x y u := by
  rw [corrN, (corrN_hasSum h x y).tsum_eq, mul_div_cancel_left₀ _ (Zp_pos h).ne']

theorem corr3_nonneg (h : Sys w U β) (x y u : X) : 0 ≤ corr3 hard w U v β x y u :=
  div_nonneg (Complex.le_def.mp (ev_nonneg h ((EntB.rl x y).hop u u)
    (((Pos.rai x).mul (Pos.low y)).mul (Pos.nu u)))).1 (Zp_pos h).le

/-- The product inequality, summed over the middle site. -/
theorem corr_convolution (h : Sys w U β) (x y : X) :
    ∑ u, corr hard w U v β x u * corr hard w U v β u y ≤
      corrN hard w U v β x y + (∑ u, corr hard w U v β u u) * corr hard w U v β x y := by
  rw [corrN_eq h, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hy : y = u
  · subst hy
    have := corr3_nonneg (hard := hard) (v := v) h x y y
    linarith [mul_comm (corr hard w U v β x y) (corr hard w U v β y y)]
  · exact corr_product h hy

/-! ### Permutations -/

theorem gs_perm (σ : Equiv.Perm X) (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, hard (σ x) = hard x) (x y : X) (N : ℕ) :
    gs hard w U v β (σ x) (σ y) N = gs hard w U v β x y N :=
  congrArg Complex.re (trace_hop_perm σ hw hU hv hσ x y N)

end Bec.Soft

#print axioms Bec.Soft.corr_convolution
#print axioms Bec.Soft.gs_le
