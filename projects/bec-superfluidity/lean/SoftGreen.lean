import SoftCoolCurv
import TorusFourier

/-! The correlation function on the torus, its density, and the free energy. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology
open Matrix ChallengeSoft Filter

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

/-- The correlation matrix is positive semidefinite. -/
theorem corr_psd (h : Sys w U β) (c : X → ℝ) :
    0 ≤ ∑ x, ∑ y, c x * c y * corr hard w U v β x y := by
  set S : Op1 X := ∑ x, (c x : ℂ) • rai hard x with hS
  set T : Op1 X := ∑ y, (c y : ℂ) • low hard y with hT
  have e : S * T = ∑ x, ∑ y, ((c x * c y : ℝ) : ℂ) • (rai hard x * low hard y) := by
    rw [hS, hT, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mul_smul_comm, Complex.ofReal_mul]
  have b₁ (x y : X) : EntB (((c x * c y : ℝ) : ℂ) • (rai hard x * low hard y)) :=
    (EntB.rl (hard := hard) x y).smul _
  have b₂ (x : X) : EntB (∑ y, ((c x * c y : ℝ) : ℂ) • (rai hard x * low hard y)) :=
    EntB.sum _ fun y => b₁ x y
  have hb : EntB (S * T) := by
    rw [e]
    exact EntB.sum _ b₂
  have hsh : Sh1 hard T 1 0 := by
    intro p q hq hne
    rw [hT, ent_sum] at hne
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [ent_smul] at hy
    exact Sh1.low y p q hq (right_ne_zero_of_mul hy)
  have ha (p q : Occ X) : ent S p q = star (ent T q p) := by
    rw [hS, hT, ent_sum, ent_sum, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ent_smul, ent_smul, star_mul', ent_low_real, ent_rai]
    congr 1
    exact (Complex.conj_ofReal _).symm
  have h₁ := xp_psd (v := v) h hsh ha hb
  have hz := Zp_pos (hard := hard) (v := v) h
  have h₂ : ev hard w U v β (S * T) =
      ((Zp hard w U v β * ∑ x, ∑ y, c x * c y * corr hard w U v β x y : ℝ) : ℂ) := by
    rw [e, ev_sum h _ b₂, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ev_sum h _ (b₁ x), Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ev_smul h (EntB.rl x y), ev_rl h]
    push_cast
    ring
  rw [xp, h₂, Complex.ofReal_re, mul_div_cancel_left₀ _ hz.ne'] at h₁
  exact h₁

/-- The density is a subgradient of the free energy. -/
theorem log_subgrad {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] {hard : X → Bool}
    {w : X → X → ℝ} {U v : X → ℝ} (hm : Hom hard w U v) (h : Sys w U β) (δ : ℝ) :
    Real.log (Zp hard w U v β) + β * δ * (vol X * gr hard w U v β 0) ≤
      Real.log (Zp hard w U (fun x => v x - δ) β) := by
  have hz := Zp_pos (hard := hard) (v := v) h
  set m := β * δ * (vol X * gr hard w U v β 0) with hmd
  have s₁ := (zs_hasSum (hard := hard) (v := v) h).mul_left (Real.exp m * (1 - m))
  have s₂ := (gr_zero_vol hm h).mul_left (Real.exp m * (β * δ))
  have h₁ := hasSum_le (fun N => ?_) (s₁.add s₂)
    (zs_hasSum (hard := hard) (v := fun x => v x - δ) h)
  · have e : Real.exp m * (1 - m) * Zp hard w U v β +
        Real.exp m * (β * δ) * (Zp hard w U v β * (vol X * gr hard w U v β 0)) =
        Real.exp m * Zp hard w U v β := by
      rw [hmd]; ring
    rw [e] at h₁
    have h₂ := Real.log_le_log (mul_pos (Real.exp_pos m) hz) h₁
    rw [Real.log_mul (Real.exp_pos m).ne' hz.ne', Real.log_exp] at h₂
    linarith
  · rw [zs_shift]
    have h₁ := Real.add_one_le_exp (β * δ * N - m)
    have h₂ : Real.exp (β * δ * N) = Real.exp m * Real.exp (β * δ * N - m) := by
      rw [← Real.exp_add]; congr 1; ring
    have h₃ : Real.exp m * (1 - m + β * δ * N) ≤ Real.exp (β * δ * N) := by
      rw [h₂]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le
    calc _ = Real.exp m * (1 - m + β * δ * N) * zs hard w U v β N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (zs_nonneg h N)

/-! ### On the torus -/

open Challenge (Torus torusWeights torusPhase normSq)

variable {d L : ℕ} {hc : Bool} {t u μ b : ℝ}

theorem Gs_pos (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) :
    TorusFourier.Pos (Gs (d := d) (L := L) hc t u μ b) := by
  have h := torus_sys (d := d) (L := L) ht hu hb
  have hm := torus_hom (d := d) (L := L) (hc := hc) t u μ
  refine ⟨gr_nonneg h, gr_neg hm h, gr_le hm h, fun c => ?_⟩
  refine (corr_psd (hard := hf d L hc) (v := fun _ => -μ) h c).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [corr_gr hm h]
  rfl

theorem logZ_subgrad (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) (δ : ℝ) :
    Real.log (Zt hc t u μ b d L) + b * δ * (vol (Torus d L) * Gs hc t u μ b (0 : Torus d L)) ≤
      Real.log (Zt hc t u (μ + δ) b d L) := by
  have h₁ := log_subgrad (torus_hom (d := d) (L := L) (hc := hc) t u μ) (torus_sys ht hu hb) δ
  have e : (fun _ : Torus d L => -(μ + δ)) = fun _ => -μ - δ := funext fun _ => by ring
  unfold Zt Gs
  rw [e]
  exact h₁

/-! ### Hard-core sites do not see the repulsion -/

theorem energy_one (v : X → ℝ) (p : Config (fun _ : X => true)) :
    energy (fun _ => (0 : ℝ)) v p = energy (fun _ => (1 : ℝ)) v p := by
  unfold energy
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := p.2 x rfl
  have h₁ : ((p.1 x : ℝ)) * ((p.1 x : ℝ) - 1) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e <;> rw [e] <;> norm_num
  rw [h₁, mul_zero, mul_zero]

theorem ham_one (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (s : ℝ) :
    ham (hard := fun _ : X => true) w (fun _ => 0) v a s = ham w (fun _ => 1) v a s := by
  funext p q
  rw [ham, ham, energy_one]

theorem partition_one (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β s : ℝ) :
    partition (fun _ : X => true) w (fun _ => 0) v a β s =
      partition (fun _ : X => true) w (fun _ => 1) v a β s := by
  unfold partition
  rw [ham_one]

theorem corr_one (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (x y : X) :
    corr (fun _ : X => true) w (fun _ => 0) v β x y = corr (fun _ => true) w (fun _ => 1) v β x y := by
  unfold corr
  rw [partition_one, ham_one]

theorem curvature_one (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β : ℝ) :
    curvature (fun _ : X => true) w (fun _ => 0) v a β = curvature (fun _ => true) w (fun _ => 1) v a β := by
  unfold curvature
  simp only [partition_one]

theorem symmCorr_one (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (x y : X) :
    symmCorr (fun _ : X => true) w (fun _ => 0) v β x y =
      symmCorr (fun _ => true) w (fun _ => 1) v β x y := by
  unfold symmCorr
  rw [corr_one, corr_one]

theorem heat₂_one (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (M : ℕ) :
    heat₂ (fun _ : X => true) w (fun _ => 0) v β M = heat₂ (fun _ => true) w (fun _ => 1) v β M := by
  unfold heat₂
  rw [ham_one]

theorem costTerm_one (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (j : X → X → X → ℝ) (x y : X) (M : ℕ) :
    costTerm (fun _ : X => true) w (fun _ => 0) v β j x y M =
      costTerm (fun _ => true) w (fun _ => 1) v β j x y M := by
  have e : anchorOp (fun _ : X => true) w (fun _ => 0) v β j x y M =
      anchorOp (fun _ => true) w (fun _ => 1) v β j x y M := by
    unfold anchorOp
    simp only [symmCorr_one]
  unfold costTerm
  rw [heat₂_one, e]

theorem wellPosed_one (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (a : X → X → ℝ) (j : X → X → X → ℝ)
    (h : WellPosed (fun _ : X => true) w (fun _ => 1) v β a j) :
    WellPosed (fun _ : X => true) w (fun _ => 0) v β a j := by
  have e : partition (fun _ : X => true) w (fun _ => 0) v a β =
      partition (fun _ => true) w (fun _ => 1) v a β := funext fun s => partition_one w v a β s
  unfold WellPosed at h ⊢
  simp only [e, ham_one, partition_one, corr_one, symmCorr_one, heat₂_one, costTerm_one]
  exact h

end Bec.Soft

#print axioms Bec.Soft.Gs_pos
#print axioms Bec.Soft.logZ_subgrad
#print axioms Bec.Soft.wellPosed_one
