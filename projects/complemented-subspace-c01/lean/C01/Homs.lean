import C01.Disjointify
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakDual
set_option linter.all false

/-! # Lattice homomorphisms

`K` is the set of positive functionals that are at most `1` on each finite supremum of positive elements of the
unit ball. Its extreme points are lattice homomorphisms, and they give an equivalent norm if the finite suprema
are bounded. -/

open Set Finset Topology

noncomputable section

namespace C01

variable (X : Type*) [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X]

/-- A list of positive elements of the unit ball. -/
def PosBall {X : Type*} [NormedAddCommGroup X] [Lattice X] (l : List X) : Prop := ∀ x ∈ l, 0 ≤ x ∧ ‖x‖ ≤ 1

/-- The linear map of a weak-star functional. -/
abbrev wlin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (φ : WeakDual ℝ X) : X →ₗ[ℝ] ℝ :=
  (WeakDual.toStrongDual φ).toLinearMap

/-- The dual set. -/
def dualK : Set (WeakDual ℝ X) := {φ | (∀ x : X, 0 ≤ x → 0 ≤ φ x) ∧ ∀ l : List X, PosBall l → φ (sup0 l) ≤ 1}

variable {X}

lemma abs_smul_eq (c : ℝ) (x : X) : |c • x| = |c| • |x| := by
  have key : ∀ c : ℝ, 0 ≤ c → ∀ x : X, |c • x| = c • |x| := fun c hc x => by
    rw [← posPart_add_negPart, ← posPart_add_negPart x, ← posPart_neg, ← smul_neg, smul_posPart hc, smul_posPart hc, posPart_neg,
      smul_add]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, key c hc]
  · rw [abs_of_nonpos hc, ← key (-c) (neg_nonneg.2 hc), neg_smul, abs_neg]

lemma sup0_nonneg (l : List X) : 0 ≤ sup0 l := (sup0_le.1 le_rfl).1

lemma sup0_append_left (l l' : List X) : sup0 l ≤ sup0 (l ++ l') :=
  sup0_le.2 ⟨sup0_nonneg _, fun x hx => (sup0_le.1 le_rfl).2 x (List.mem_append_left _ hx)⟩

lemma sup0_append_right (l l' : List X) : sup0 l' ≤ sup0 (l ++ l') :=
  sup0_le.2 ⟨sup0_nonneg _, fun x hx => (sup0_le.1 le_rfl).2 x (List.mem_append_right _ hx)⟩

lemma PosBall.append {l l' : List X} (h : PosBall l) (h' : PosBall l') : PosBall (l ++ l') := fun x hx =>
  (List.mem_append.1 hx).elim (h x) (h' x)

lemma dualK_abs_le {φ : WeakDual ℝ X} (h : φ ∈ dualK X) (x : X) : φ |x| ≤ ‖x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [norm_eq_zero.1 h0.symm, abs_zero, map_zero, norm_zero]
  have h1 : 0 ≤ ‖x‖⁻¹ • |x| := smul_nonneg (by positivity) (abs_nonneg _)
  have h2 := h.2 [‖x‖⁻¹ • |x|] (by
    intro y hy
    rw [List.mem_singleton] at hy; subst hy
    exact ⟨h1, by rw [norm_smul, norm_abs_eq_norm, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']⟩)
  rw [sup0_cons, sup0_nil, sup_eq_left.2 h1, map_smul, smul_eq_mul, inv_mul_le_iff₀ h0, mul_one] at h2
  exact h2

lemma pos_abs_le {φ : X →ₗ[ℝ] ℝ} (h : Pos φ) (x : X) : |φ x| ≤ φ |x| :=
  abs_le'.2 ⟨h.mono (le_abs_self x), by rw [← map_neg]; exact h.mono (neg_le_abs x)⟩

lemma dualK_norm_le {φ : WeakDual ℝ X} (h : φ ∈ dualK X) : ‖WeakDual.toStrongDual φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, Real.norm_eq_abs]; exact (pos_abs_le (φ := wlin φ) h.1 x).trans (dualK_abs_le h x)

lemma isCompact_dualK : IsCompact (dualK X) := by
  refine (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ X) 1).of_isClosed_subset ?_ fun φ h => ?_
  · have h1 : dualK X = (⋂ x : X, ⋂ _ : 0 ≤ x, {φ | 0 ≤ φ x}) ∩ ⋂ l : List X, ⋂ _ : PosBall l, {φ | φ (sup0 l) ≤ 1} := by
      ext φ; simp [dualK]
    rw [h1]
    exact (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le continuous_const (WeakDual.eval_continuous x)).inter
      (isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (WeakDual.eval_continuous _) continuous_const)
  · rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]; exact dualK_norm_le h

/-- A positive functional below an element of `K` is continuous. -/
lemma exists_weak {φ : WeakDual ℝ X} (h : φ ∈ dualK X) {ψ : X →ₗ[ℝ] ℝ} (h1 : Pos ψ) (h2 : Pos (wlin φ - ψ)) :
    ∃ ψ' : WeakDual ℝ X, ∀ x, ψ' x = ψ x := by
  refine ⟨StrongDual.toWeakDual (ψ.mkContinuous 1 fun x => ?_), fun x => rfl⟩
  rw [one_mul, Real.norm_eq_abs]
  have h3 : 0 ≤ φ |x| - ψ |x| := h2 |x| (abs_nonneg x)
  exact ((pos_abs_le h1 x).trans (by linarith)).trans (dualK_abs_le h x)

lemma zero_mem_dualK : (0 : WeakDual ℝ X) ∈ dualK X := ⟨fun x _ => le_rfl, fun l _ => zero_le_one⟩

/-- The size of a positive functional on the finite suprema. -/
def qK (φ : WeakDual ℝ X) : ℝ := sSup {r | ∃ l : List X, PosBall l ∧ φ (sup0 l) = r}

lemma posBall_nil : PosBall ([] : List X) := by intro x hx; simp at hx

lemma qK_nonneg_of {φ : WeakDual ℝ X} {B : ℝ} (hB : ∀ l : List X, PosBall l → φ (sup0 l) ≤ B) :
    (∀ l : List X, PosBall l → φ (sup0 l) ≤ qK φ) ∧ 0 ≤ qK φ ∧ qK φ ≤ B := by
  have h1 : ∀ l : List X, PosBall l → φ (sup0 l) ≤ qK φ := fun l hl =>
    le_csSup ⟨B, by rintro _ ⟨l, hl, rfl⟩; exact hB l hl⟩ ⟨l, hl, rfl⟩
  refine ⟨h1, by simpa using h1 [] posBall_nil, csSup_le ⟨_, [], posBall_nil, rfl⟩ ?_⟩
  rintro _ ⟨l, hl, rfl⟩; exact hB l hl

/-- If `φ` is an extreme point of `K` and `φ = s ψ + χ` with `ψ, χ` in the right multiples of `K`, then `ψ = φ`. -/
lemma extreme_eq {φ ψ χ : WeakDual ℝ X} (h : φ ∈ (dualK X).extremePoints ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (hψ : ψ ∈ dualK X) (hχ : χ ∈ dualK X) (he : φ = s • ψ + (1 - s) • χ) : ψ = φ :=
  (mem_extremePoints_iff_left.1 h).2 ψ hψ χ hχ ⟨s, 1 - s, h0, by linarith, by ring, he.symm⟩

lemma smul_mem_dualK {ψ : WeakDual ℝ X} (h1 : ∀ x : X, 0 ≤ x → 0 ≤ ψ x) {s r : ℝ} (hr : 0 ≤ r)
    (h2 : ∀ l : List X, PosBall l → ψ (sup0 l) ≤ s) (h3 : r * s ≤ 1) : r • ψ ∈ dualK X :=
  ⟨fun x hx => mul_nonneg hr (h1 x hx), fun l hl => (mul_le_mul_of_nonneg_left (h2 l hl) hr).trans h3⟩

/-- An extreme point of `K` is a lattice homomorphism. -/
theorem homAt_of_extreme {φ : WeakDual ℝ X} (h : φ ∈ (dualK X).extremePoints ℝ) (a : X) : HomAt (wlin φ) a := by
  have hK : φ ∈ dualK X := h.1
  have hp : Pos (wlin φ) := hK.1
  obtain ⟨ψ₀, h1, h2, h3, h4⟩ := exists_pos_split hp a
  obtain ⟨ψ, hψ⟩ := exists_weak hK h1 h2
  obtain ⟨χ, hχ⟩ := exists_weak hK h2 (ψ := wlin φ - ψ₀) (by rw [sub_sub_cancel]; exact h1)
  have hψ0 : ∀ x : X, 0 ≤ x → 0 ≤ ψ x := fun x hx => by rw [hψ]; exact h1 x hx
  have hχ0 : ∀ x : X, 0 ≤ x → 0 ≤ χ x := fun x hx => by rw [hχ]; exact h2 x hx
  have hadd : ∀ x, ψ x + χ x = φ x := fun x => by rw [hψ, hχ, LinearMap.sub_apply]; exact add_sub_cancel _ _
  have hlin : ∀ l l' : List X, PosBall l → PosBall l' → ψ (sup0 l) + χ (sup0 l') ≤ 1 := fun l l' hl hl' => by
    have e1 : ψ (sup0 l) ≤ ψ (sup0 (l ++ l')) := (show Pos (wlin ψ) from hψ0).mono (sup0_append_left l l')
    have e2 : χ (sup0 l') ≤ χ (sup0 (l ++ l')) := (show Pos (wlin χ) from hχ0).mono (sup0_append_right l l')
    have e3 := hK.2 _ (hl.append hl')
    rw [← hadd] at e3; linarith
  obtain ⟨q1, q2, q3⟩ := qK_nonneg_of (φ := ψ) (B := 1) fun l hl => by simpa using hlin l [] hl posBall_nil
  obtain ⟨r1, r2, r3⟩ := qK_nonneg_of (φ := χ) (B := 1 - qK ψ) fun l' hl' => by
    have := (qK_nonneg_of (φ := ψ) (B := 1 - χ (sup0 l')) fun l hl => by linarith [hlin l l' hl hl']).2.2
    linarith
  -- a functional of size zero vanishes
  have hvan : ∀ θ : WeakDual ℝ X, (∀ x : X, 0 ≤ x → 0 ≤ θ x) → (∀ l : List X, PosBall l → θ (sup0 l) ≤ 0) → ∀ x : X, 0 ≤ x → θ x = 0 := by
    intro θ h5 h6 x hx
    have h7 : (2 : ℝ) • θ ∈ dualK X := smul_mem_dualK h5 (by norm_num) h6 (by norm_num)
    refine le_antisymm ?_ (h5 x hx)
    by_contra h8
    have h9 : 0 < θ x := not_le.1 h8
    have h10 : (‖x‖ / θ x + 1) • θ ∈ dualK X := smul_mem_dualK h5 (by positivity) h6 (by simp)
    have h11 : (‖x‖ / θ x + 1) * θ |x| ≤ ‖x‖ := dualK_abs_le h10 x
    rw [abs_of_nonneg hx, add_mul, div_mul_cancel₀ _ h9.ne'] at h11
    linarith
  rcases q2.eq_or_lt with hs | hs
  · left
    have h5 := hvan ψ hψ0 (by rw [hs]; exact q1) a⁺ (posPart_nonneg a)
    have h6 := hadd a⁺
    rw [hχ, h4, h5, add_zero] at h6
    exact h6.symm
  rcases q3.eq_or_lt with ht | ht
  · right
    have h5 := hvan χ hχ0 (fun l hl => (r1 l hl).trans (by linarith)) a⁻ (negPart_nonneg a)
    have h6 := hadd a⁻
    rw [hψ, h3, h5, add_zero] at h6
    exact h6.symm
  · right
    have ht' : 0 < 1 - qK ψ := by linarith
    have e1 : (qK ψ)⁻¹ • ψ ∈ dualK X := smul_mem_dualK hψ0 (by positivity) q1 (by rw [inv_mul_cancel₀ hs.ne'])
    have e2 : (1 - qK ψ)⁻¹ • χ ∈ dualK X := smul_mem_dualK hχ0 (by positivity) (fun l hl => (r1 l hl).trans r3)
      (by rw [inv_mul_cancel₀ ht'.ne'])
    have e3 := extreme_eq h hs ht e1 e2 (by
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hs.ne', mul_inv_cancel₀ ht'.ne', one_smul, one_smul]
      exact DFunLike.ext _ _ fun x => (hadd x).symm)
    have e4 : (qK ψ)⁻¹ * ψ a⁻ = φ a⁻ := congrArg (fun θ : WeakDual ℝ X => θ a⁻) e3
    rw [hψ, h3, mul_zero] at e4
    exact e4.symm

/-- The size of a nonzero extreme point is one, and is attained on single elements. -/
lemma exists_near_one {φ : WeakDual ℝ X} (h : φ ∈ (dualK X).extremePoints ℝ) (h0 : φ ≠ 0) {r : ℝ} (hr : r < 1) (hr0 : 0 ≤ r) :
    ∃ x : X, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ r < φ x := by
  have hK : φ ∈ dualK X := h.1
  have hp : Pos (wlin φ) := hK.1
  by_contra hcon
  push Not at hcon
  have h1 : ∀ l : List X, PosBall l → φ (sup0 l) ≤ r := by
    intro l
    induction l with
    | nil => intro _; simpa using hr0
    | cons x l ih =>
      intro hl
      have h2 := (homAt_of_extreme h (x - sup0 l)).sup hp
      have h3 : φ (sup0 (x :: l)) = max (φ x) (φ (sup0 l)) := h2
      rw [h3]
      exact max_le (hcon x (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
  -- so a larger multiple of `φ` is in `K`
  let r' : ℝ := max r (1 / 2)
  have hr1 : 0 < r' := lt_max_of_lt_right (by norm_num)
  have hr2 : r' < 1 := max_lt hr (by norm_num)
  have h2 : r'⁻¹ • φ ∈ dualK X := smul_mem_dualK hK.1 (by positivity) (fun l hl => (h1 l hl).trans (le_max_left r (1 / 2)))
    (by change r'⁻¹ * r' ≤ 1; rw [inv_mul_cancel₀ hr1.ne'])
  have h3 := extreme_eq h hr1 hr2 h2 zero_mem_dualK (by rw [smul_smul, mul_inv_cancel₀ hr1.ne', one_smul, smul_zero, add_zero])
  refine h0 (DFunLike.ext _ _ fun x => ?_)
  have h4 : r'⁻¹ * φ x = φ x := congrArg (fun θ : WeakDual ℝ X => θ x) h3
  have h5 : (1 - r') * φ x = 0 := by
    have : φ x = r' * φ x := by
      calc φ x = r' * (r'⁻¹ * φ x) := by rw [mul_inv_cancel_left₀ hr1.ne']
        _ = _ := by rw [h4]
    linarith
  exact (mul_eq_zero.1 h5).resolve_left (by linarith)

/-- Distinct nonzero extreme points have a distance of at least `1/2`. -/
theorem dist_extreme {φ ψ : WeakDual ℝ X} (h : φ ∈ (dualK X).extremePoints ℝ) (h' : ψ ∈ (dualK X).extremePoints ℝ) (h0 : φ ≠ 0)
    (h0' : ψ ≠ 0) (hne : φ ≠ ψ) : 1 / 2 ≤ dist (WeakDual.toStrongDual φ) (WeakDual.toStrongDual ψ) := by
  have hp : Pos (wlin φ) := h.1.1
  have hp' : Pos (wlin ψ) := h'.1.1
  obtain ⟨x, hx, hx1, hxφ⟩ := exists_near_one h h0 (show (1 / 2 : ℝ) < 1 by norm_num) (by norm_num)
  have hpos : 0 < φ x := by linarith
  have key : ∃ z, 0 < φ z ∧ ψ z ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ y, φ y * ψ x ≤ φ x * ψ y := fun y => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hψx := hcon x hpos
      have h2 := hcon (φ x • y - φ y • x + (ε / ψ x) • x) (by
        rw [map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have : 0 < ε / ψ x * φ x := by positivity
        linarith)
      rw [map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hψx.ne'] at h2
      linarith
    have h3 : ∀ y, φ x * ψ y = φ y * ψ x := fun y => le_antisymm (by
      have := h1 (-y); rw [map_neg, map_neg] at this; linarith) (h1 y)
    -- the factor is one
    have h4 : ∀ {θ η : WeakDual ℝ X}, θ ∈ (dualK X).extremePoints ℝ → η ∈ dualK X → θ ≠ 0 → ∀ a b : ℝ, 0 < a →
        (∀ y, a * η y = θ y * b) → b ≤ a := by
      intro θ η hθ hη hθ0 a b ha hab
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy, hy1, hyθ⟩ := exists_near_one hθ hθ0 (show a / b < 1 by rwa [div_lt_one (ha.trans hlt)]) (by have := ha.trans hlt; positivity)
      rw [div_lt_iff₀ (ha.trans hlt), ← hab] at hyθ
      have h5 := dualK_abs_le hη y
      rw [abs_of_nonneg hy] at h5
      nlinarith
    have hψx := hcon x hpos
    have h5 := h4 h h'.1 h0 (φ x) (ψ x) hpos h3
    have h6 := h4 h' h.1 h0' (ψ x) (φ x) hψx fun y => by rw [mul_comm, ← h3 y, mul_comm]
    have h7 : φ x = ψ x := le_antisymm h6 h5
    refine hne (DFunLike.ext _ _ fun y => ?_)
    have := h3 y
    rw [h7] at this
    exact (mul_left_cancel₀ hψx.ne' (this.trans (mul_comm _ _))).symm
  obtain ⟨z, hz, hz'⟩ := key
  let t : ℝ := φ x / φ z
  have ht : 0 ≤ t := by positivity
  let y : X := x ⊓ t • z⁺
  have hy0 : 0 ≤ y := le_inf hx (smul_nonneg ht (posPart_nonneg z))
  have e1 : φ y = φ x := by
    have h1 : φ y = min (φ x) (φ (t • z⁺)) := (homAt_of_extreme h (x - t • z⁺)).inf hp
    have h2 : φ z⁺ = max (φ z) 0 := (homAt_of_extreme h z).posPart hp
    rw [h1, map_smul, h2, max_eq_left hz.le, smul_eq_mul, div_mul_cancel₀ _ hz.ne', min_self]
  have e2 : ψ y ≤ 0 := by
    have h1 : ψ y = min (ψ x) (ψ (t • z⁺)) := (homAt_of_extreme h' (x - t • z⁺)).inf hp'
    have h2 : ψ z⁺ = max (ψ z) 0 := (homAt_of_extreme h' z).posPart hp'
    rw [h1, map_smul, h2, max_eq_right hz', smul_zero]; exact min_le_right _ _
  have hy1 : ‖y‖ ≤ 1 := (norm_mono hy0 inf_le_left).trans hx1
  rw [dist_eq_norm]
  have h1 := (WeakDual.toStrongDual φ - WeakDual.toStrongDual ψ).le_of_opNorm_le_of_le le_rfl hy1
  rw [mul_one] at h1
  have h2 : (WeakDual.toStrongDual φ - WeakDual.toStrongDual ψ) y = φ y - ψ y := rfl
  rw [h2, e1, Real.norm_eq_abs] at h1
  linarith [le_abs_self (φ x - ψ y)]

/-! ### The equivalent norm -/

instance : LocallyConvexSpace ℝ (WeakDual ℝ X) := WeakBilin.locallyConvexSpace (𝕜 := ℝ) (B := topDualPairing ℝ X)

/-- The maximum of `φ |x|` over `K` is attained at an extreme point. -/
lemma exists_max (x : X) : ∃ φ ∈ (dualK X).extremePoints ℝ, ∀ ψ ∈ dualK X, ψ |x| ≤ φ |x| := by
  obtain ⟨φ₀, h1, h2⟩ := (isCompact_dualK (X := X)).exists_isMaxOn ⟨0, zero_mem_dualK⟩ (WeakDual.eval_continuous |x|).continuousOn
  let F : Set (WeakDual ℝ X) := {φ ∈ dualK X | φ₀ |x| ≤ φ |x|}
  have hF : IsCompact F := isCompact_dualK.inter_right (isClosed_le continuous_const (WeakDual.eval_continuous |x|))
  obtain ⟨φ, hφ⟩ := hF.extremePoints_nonempty ⟨φ₀, h1, le_rfl⟩
  have hext : IsExtreme ℝ (dualK X) F := by
    refine ⟨fun φ h => h.1, ?_⟩
    rintro φ₁ h3 φ₂ h4 φ ⟨h5, h6⟩ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨h3, ?_⟩
    have e1 : φ₁ |x| ≤ φ₀ |x| := h2 h3
    have e2 : φ₂ |x| ≤ φ₀ |x| := h2 h4
    have e3 : φ₀ |x| ≤ a * φ₁ |x| + b * φ₂ |x| := h6
    by_contra h7
    rw [not_le] at h7
    have e4 := mul_lt_mul_of_pos_left h7 ha
    have e5 := mul_le_mul_of_nonneg_left e2 hb.le
    have e6 : a * φ₀ |x| + b * φ₀ |x| = φ₀ |x| := by rw [← add_mul, hab, one_mul]
    linarith
  exact ⟨φ, hext.extremePoints_subset_extremePoints hφ, fun ψ hψ => (h2 hψ).trans hφ.1.2⟩

/-- The norm that is given by `K`. -/
def pK : Seminorm ℝ X := Seminorm.ofSMulLE (fun x => (exists_max x).choose |x|) (by simp)
  (fun x y => by
    have h1 := (exists_max x).choose_spec.2 _ (exists_max (x + y)).choose_spec.1.1
    have h2 := (exists_max y).choose_spec.2 _ (exists_max (x + y)).choose_spec.1.1
    have h3 := (show Pos (wlin (exists_max (x + y)).choose) from (exists_max (x + y)).choose_spec.1.1.1).mono (abs_add_le x y)
    rw [map_add] at h3
    exact h3.trans (add_le_add h1 h2))
  (fun r x => by
    have h1 := (exists_max x).choose_spec.2 _ (exists_max (r • x)).choose_spec.1.1
    have h2 : ∀ θ : WeakDual ℝ X, θ |r • x| = |r| * θ |x| := fun θ => by rw [abs_smul_eq, map_smul, smul_eq_mul]
    refine (le_of_eq (h2 _)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg r))

lemma le_pK {φ : WeakDual ℝ X} (h : φ ∈ dualK X) (x : X) : φ |x| ≤ pK x := (exists_max x).choose_spec.2 φ h

lemma pK_attained (x : X) : ∃ φ ∈ (dualK X).extremePoints ℝ, pK x = φ |x| := ⟨_, (exists_max x).choose_spec.1, rfl⟩

lemma pK_le (x : X) : pK x ≤ ‖x‖ := by
  obtain ⟨φ, h, h1⟩ := pK_attained x
  rw [h1]; exact dualK_abs_le h.1 x

lemma norm_le_pK {C : ℝ} (hC : 0 < C) (hl : ∀ l : List X, PosBall l → ‖sup0 l‖ ≤ C) (x : X) : C⁻¹ * ‖x‖ ≤ pK x := by
  obtain ⟨ψ, h1, h2⟩ := exists_le_sublinear (fun x : X => ‖x⁺‖) (fun c hc x => by
    rw [smul_posPart hc.le, norm_smul, Real.norm_of_nonneg hc.le])
    (fun x y => (norm_mono (posPart_nonneg _) (posPart_add_le x y)).trans (norm_add_le _ _)) |x| ‖x‖ (fun t => by
    rcases le_total 0 t with ht | ht
    · rw [smul_posPart ht, posPart_eq_self.2 (abs_nonneg x), norm_smul, Real.norm_of_nonneg ht, norm_abs_eq_norm]
    · exact (mul_nonpos_of_nonpos_of_nonneg ht (norm_nonneg _)).trans (norm_nonneg _))
  have h3 : ∀ y : X, ‖y⁺‖ ≤ ‖y‖ := fun y => norm_le_norm_of_abs_le_abs (by
    rw [abs_of_nonneg (posPart_nonneg y)]; exact sup_le (le_abs_self y) (abs_nonneg y))
  let ψ' : WeakDual ℝ X := StrongDual.toWeakDual (ψ.mkContinuous 1 fun y => by
    rw [one_mul, Real.norm_eq_abs]
    refine abs_le'.2 ⟨(h2 y).trans (h3 y), ?_⟩
    rw [← map_neg, ← norm_neg]; exact (h2 (-y)).trans (h3 (-y)))
  have h4 : C⁻¹ • ψ' ∈ dualK X := smul_mem_dualK (s := C) (fun y hy => by
      have := h2 (-y)
      rw [map_neg, posPart_eq_zero.2 (neg_nonpos.2 hy), norm_zero] at this
      change 0 ≤ ψ y; linarith) (by positivity) (fun l hll => ((h2 _).trans (h3 _)).trans (hl l hll)) (by rw [inv_mul_cancel₀ hC.ne'])
  have h5 : C⁻¹ * ψ |x| ≤ pK x := le_pK h4 x
  rwa [h1] at h5

end C01
