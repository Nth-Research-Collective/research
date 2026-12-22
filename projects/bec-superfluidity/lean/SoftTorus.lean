import SoftPressure
import SoftMirrorMain
import TorusShape
import TorusFlow

/-! The homogeneous torus: shape of the correlation, and the stiffness bound for the flat flow. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Challenge (Torus torusWeights torusPhase normSq direction)
open TorusGeom TorusFlow

variable {d L : ℕ} {hc : Bool} {t u μ b : ℝ}

/-- All sites are hard core, or all are soft. -/
abbrev hf (d L : ℕ) (hc : Bool) : Torus d L → Bool := fun _ => hc

theorem torus_sys (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) :
    Sys (torusWeights t : Torus d L → Torus d L → ℝ) (fun _ => u) b :=
  ⟨hb, fun _ => hu, weight_nonneg ht, weight_symm t, weight_diag t⟩

theorem torus_hom (t u μ : ℝ) :
    Hom (hf d L hc) (torusWeights t) (fun _ => u) fun _ => -μ :=
  ⟨fun c x y => by rw [add_comm c x, add_comm c y, weight_add], fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

variable (hc t u μ b) in
/-- The correlation at a displacement. -/
def Gs (r : Torus d L) : ℝ := gr (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b r

theorem shape (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) :
    TorusShape.Shape (Gs (d := d) (L := L) hc t u μ b) := by
  have h := torus_sys (d := d) (L := L) ht hu hb
  refine ⟨fun r => corr_nonneg h 0 r, fun i r => ?_, fun i r j k hjk hk => ?_⟩
  · have e := corr_perm (hard := hf d L hc) (U := fun _ => u) (v := fun _ => -μ) (β := b)
      ⟨flipC i 0, flipC i 0, refl_refl i 0, refl_refl i 0⟩ (weight_refl (d := d) (L := L) t i 0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 0 r
    change corr _ _ _ _ _ (flipC i 0 0) (flipC i 0 r) = _ at e
    have h₀ : flipC i 0 (0 : Torus d L) = 0 := by
      funext k
      by_cases hk : k = i <;> simp [flipC, hk]
    have h₁ : flipC i 0 r = Function.update r i (-r i) := by simp [flipC]
    rw [h₀, h₁] at e
    exact e
  · have step {j : ℕ} (hj : j < (L + 3) / 2) :
        Gs hc t u μ b (Function.update r i ((j + 1 : ℕ) : ZMod (L + 3))) ≤
          Gs hc t u μ b (Function.update r i (j : ZMod (L + 3))) := by
      have hx : (mirror (d := d) t μ i (j : ZMod (L + 3))).A 0 := by
        change ((j : ZMod (L + 3)) - 0).val < _
        rw [sub_zero, ZMod.val_natCast_of_lt (by omega)]
        exact hj
      have hy : (mirror (d := d) t μ i (j : ZMod (L + 3))).A
          (Function.update r i (j : ZMod (L + 3))) := by
        change ((j : ZMod (L + 3)) - Function.update r i (j : ZMod (L + 3)) i).val < _
        rw [Function.update_self, sub_self, ZMod.val_zero]
        omega
      have hm := corr_mirror_le (hard := hf d L hc) h (R := mirror (d := d) t μ i (j : ZMod (L + 3)))
        (fun _ => rfl) (fun _ => rfl) hx hy
      have e : (mirror (d := d) t μ i (j : ZMod (L + 3))).θ (Function.update r i (j : ZMod (L + 3))) =
          Function.update r i ((j + 1 : ℕ) : ZMod (L + 3)) := by
        change flipC i _ _ = _
        unfold flipC
        rw [Function.update_self, Function.update_idem]
        congr 1
        push_cast
        ring
      rw [e] at hm
      exact hm
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (step (by omega)).trans (ih (by omega))

/-! ### The flat flow -/

section Flat

variable (t) (a : Torus d L → ℝ)

def flat (_z x y : Torus d L) : ℝ := torusWeights t x y * torusPhase a x y / vol (Torus d L)

theorem flat_antisymm (z : Torus d L) : Challenge.IsAntisymm (flat t a z) := fun x y => by
  unfold flat
  rw [phase_antisymm a x y, weight_symm t y x]
  ring

theorem flat_support (z x y : Torus d L) (h : torusWeights t x y = 0) : flat t a z x y = 0 := by
  simp [flat, h]

theorem flat_div (ha : ∀ x, a (x + direction 0) = a x) (z x : Torus d L) :
    ∑ y, flat t a z x y = 0 := by
  rw [sum_phase a _ x fun y hy => by simp [flat, hy]]
  unfold flat
  have h₁ : torusPhase a x (x - direction 0) = a (x - direction 0) := by
    have := phase_up a (x - direction 0)
    rwa [sub_add_cancel] at this
  have h₂ : a (x - direction 0) = a x := by
    have := ha (x - direction 0)
    rwa [sub_add_cancel, eq_comm] at this
  rw [h₁, h₂, phase_down, weight_pos ⟨0, Or.inl (by rw [sub_add_cancel])⟩,
    weight_pos ⟨0, Or.inr rfl⟩]
  ring

theorem flat_pairing : ∑ z, ∑ x, ∑ y, torusPhase a x y * flat t a z x y = 2 * t * normSq a := by
  have hV := (vol_pos (X := Torus d L)).ne'
  have e : ∑ x, ∑ y, torusPhase a x y * (torusWeights t x y * torusPhase a x y / vol (Torus d L)) =
      2 * t * normSq a / vol (Torus d L) := by
    rw [← sum_sq a t, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold flat
  rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change vol (Torus d L) * _ = _
  field_simp

end Flat

variable (hc t u μ b) in
/-- The cost of the weighted anchors on the bond at the origin, times `V²`. -/
def Tw (d L : ℕ) : ℝ :=
  av (torusWeights t) (fun _ => u) (fun _ => -μ) b fun M =>
    qf (hf d L hc) (wq (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0 (direction 0))
      (wq (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0 (direction 0))
      (bd (hf d L hc) 0 (direction 0) M)

theorem costTerm_av {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool} {w : X → X → ℝ}
    {U v : X → ℝ} {β : ℝ} (h : Sys w U β) (j : X → X → X → ℝ) (x y : X) :
    (∑' M, costTerm hard w U v β j x y M) / ∑' M, (trace (heat₂ hard w U v β M)).re =
      av w U v β fun M => qf hard (fun z => cw hard w U v β j z x y) (fun z => cw hard w U v β j z x y)
        (mat hard M M (K2 hard x y)) := by
  have e : ∑' M, costTerm hard w U v β j x y M = ∑' M, tr2 w U v β
      (qf hard (fun z => cw hard w U v β j z x y) (fun z => cw hard w U v β j z x y)
        (mat hard M M (K2 hard x y))) := tsum_congr fun M => costTerm_eq x y M
  rw [(e2_trace_hasSum h).tsum_eq, av, e]

theorem flat_flowCost (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) (a : Torus d L → ℝ) :
    vol (Torus d L) ^ 2 * flowCost (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b (flat t a) =
      t * normSq a * Tw hc t u μ b d L := by
  have h := torus_sys (d := d) (L := L) ht hu hb
  have hm := torus_hom (d := d) (L := L) (hc := hc) t u μ
  have hV := (vol_pos (X := Torus d L)).ne'
  let W : Torus d L → Torus d L → Torus d L → ℝ :=
    wq (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b
  let c : Torus d L → Torus d L → ℝ := fun x y =>
    av (torusWeights t) (fun _ => u) (fun _ => -μ) b fun M =>
      qf (hf d L hc) (W x y) (W x y) (mat (hf d L hc) M M (K2 (hf d L hc) x y))
  have tT (x y x' y' : Torus d L) : Tame (hf d L hc) fun M =>
      qf (hf d L hc) (W x y) (W x y) (mat (hf d L hc) M M (K2 (hf d L hc) x' y')) :=
    Tame.qf _ _ (Tame.K2 x' y')
  have hW (x y : Torus d L) : W y x = W x y := funext fun z => by
    change (_ * _)⁻¹ = (_ * _)⁻¹
    rw [mul_comm]
  have hT : Tw hc t u μ b d L = c 0 (direction 0) + c (direction 0) 0 := by
    change av _ _ _ _ _ = av _ _ _ _ _ + av _ _ _ _ _
    rw [hW 0 (direction 0), ← av_add h (tT _ _ _ _) (tT _ _ _ _)]
    congr 1
    funext M
    exact qf_add_bond _ _ _ _
  have hshift (z x y : Torus d L) : c (z + x) (z + y) = c x y := bond_shift hm h z x y
  have h₁ : vol (Torus d L) ^ 2 * flowCost (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b
      (flat t a) = ∑ x, ∑ y, torusWeights t x y * torusPhase a x y ^ 2 * c x y := by
    rw [flowCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hw : torusWeights t x y = 0
    · rw [hw]; ring
    rw [costTerm_av h]
    have e : (fun z => cw (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b (flat t a) z x y) =
        fun z => (torusPhase a x y / vol (Torus d L)) * W x y z := by
      funext z
      change flat t a z x y / _ = _ * (_ * _)⁻¹
      unfold flat
      rw [mul_assoc (torusWeights t x y), ← div_eq_mul_inv, div_div, div_div]
      rw [mul_left_comm (vol (Torus d L)), mul_div_mul_left _ _ hw]
    rw [e]
    simp only [qf_smul]
    rw [av_smul h (tT x y x y)]
    change _ = _ * _ * c x y
    change vol (Torus d L) ^ 2 * (torusWeights t x y * (_ * c x y)) = _
    field_simp
  have h₂ : ∑ x, ∑ y, torusWeights t x y * torusPhase a x y ^ 2 * c x y =
      ∑ x, ∑ y, torusWeights t x y * torusPhase a x y ^ 2 * c y x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [weight_symm t y x, phase_antisymm a x y, neg_sq]
  have h₃ : ∑ x, ∑ y, torusWeights t x y * torusPhase a x y ^ 2 * c x y +
      ∑ x, ∑ y, torusWeights t x y * torusPhase a x y ^ 2 * c y x =
      2 * t * normSq a * Tw hc t u μ b d L := by
    rw [← sum_sq a t, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : torusPhase a x y = 0
    · rw [hp]; ring
    have key : c x y + c y x = Tw hc t u μ b d L := by
      rw [hT]
      rcases phase_support a hp with e | e
      · have e₁ := hshift y (direction 0) 0
        have e₂ := hshift y 0 (direction 0)
        rw [add_zero, ← e] at e₁ e₂
        rw [e₁, e₂, add_comm]
      · have e₁ := hshift x (direction 0) 0
        have e₂ := hshift x 0 (direction 0)
        rw [add_zero, ← e] at e₁ e₂
        rw [e₁, e₂]
    rw [← key]
    ring
  rw [← h₂, ← h₁] at h₃
  linarith

/-- The stiffness bound: the stiffness times the cost per squared density is at least four. -/
theorem stiff_ge (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) (a : Torus d L → ℝ)
    (ha : ∀ x, a (x + direction 0) = a x) (hpos : 0 < normSq a) {B : ℝ} (hB : 0 < B)
    (hT : Tw hc t u μ b d L ≤ vol (Torus d L) ^ 2 * B) :
    4 / B ≤ curvature (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) (torusPhase a) b /
      (2 * t * normSq a) := by
  have h := torus_sys (d := d) (L := L) ht hu hb
  have hV := vol_pos (X := Torus d L)
  have hflow := flow_inequality_soft (hard := hf d L hc) (v := fun _ => -μ) h (connected ht)
    (phase_antisymm a) (flat_antisymm t a) (flat_support t a) (flat_div t a ha)
  rw [flat_pairing] at hflow
  have hcost := flat_flowCost (hc := hc) (μ := μ) ht hu hb a
  set F := flowCost (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b (flat t a)
  set Y := curvature (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) (torusPhase a) b
  set n := normSq a
  have hF₁ : F ≤ t * n * B := by
    have h₁ : vol (Torus d L) ^ 2 * F ≤ vol (Torus d L) ^ 2 * (t * n * B) := by
      rw [hcost]
      have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ t * n)
      linarith
    exact le_of_mul_le_mul_left h₁ (by positivity)
  have hF₀ : 0 ≤ F := by
    have hn : 0 ≤ Tw hc t u μ b d L := av_nonneg h fun M => qf_nn (fun z => ?_) (fun z => ?_) (bd_nn _ _)
    · have : 0 ≤ vol (Torus d L) ^ 2 * F := by rw [hcost]; positivity
      exact nonneg_of_mul_nonneg_right this (by positivity)
    all_goals
      exact inv_nonneg.mpr (mul_nonneg (symmCorr_pos (hard := hf d L hc) (v := fun _ => -μ) h
        (connected ht) _ _).le (symmCorr_pos (hard := hf d L hc) (v := fun _ => -μ) h (connected ht) _ _).le)
  have hYF : 0 < Y * F := lt_of_lt_of_le (by positivity) hflow
  have hY : 0 < Y := pos_of_mul_pos_left hYF hF₀
  rw [div_le_div_iff₀ hB (by positivity)]
  have h₁ : 2 * (2 * t * n) ^ 2 ≤ Y * (t * n * B) := hflow.le.trans (mul_le_mul_of_nonneg_left hF₁ hY.le)
  have h₂ : t * n * (4 * (2 * t * n)) ≤ t * n * (Y * B) := by linarith
  exact le_of_mul_le_mul_left h₂ (by positivity)

end Bec.Soft

#print axioms Bec.Soft.shape
#print axioms Bec.Soft.stiff_ge
