import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Tactic
set_option linter.all false

/-! # Positive functionals on a Banach lattice

An inequality between lattice expressions holds if it holds for each positive functional that behaves as
a lattice homomorphism on the finitely many elements in the expressions. -/

open Set

noncomputable section

namespace C01

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X]

/-- A positive functional. -/
def Pos (φ : X →ₗ[ℝ] ℝ) : Prop := ∀ x, 0 ≤ x → 0 ≤ φ x

lemma Pos.mono {φ : X →ₗ[ℝ] ℝ} (h : Pos φ) {x y : X} (hxy : x ≤ y) : φ x ≤ φ y := by
  have := h _ (sub_nonneg.2 hxy); rw [map_sub] at this; linarith

lemma smul_posPart {t : ℝ} (ht : 0 ≤ t) (a : X) : (t • a)⁺ = t • a⁺ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  refine le_antisymm (sup_le (smul_le_smul_of_nonneg_left le_sup_left ht.le) (smul_nonneg ht.le le_sup_right)) ?_
  have h1 : a⁺ ≤ t⁻¹ • (t • a)⁺ := sup_le (by
    have := smul_le_smul_of_nonneg_left (le_posPart (t • a)) (inv_nonneg.2 ht.le)
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this) (smul_nonneg (inv_nonneg.2 ht.le) (posPart_nonneg _))
  have h2 := smul_le_smul_of_nonneg_left h1 ht.le
  rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at h2

lemma posPart_add_le (a b : X) : (a + b)⁺ ≤ a⁺ + b⁺ :=
  sup_le (add_le_add (le_posPart a) (le_posPart b)) (add_nonneg (posPart_nonneg a) (posPart_nonneg b))

lemma norm_mono {a b : X} (ha : 0 ≤ a) (hab : a ≤ b) : ‖a‖ ≤ ‖b‖ :=
  norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)])

/-- The Hahn-Banach theorem for a sublinear functional and one vector. -/
lemma exists_le_sublinear (N : X → ℝ) (h1 : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (h2 : ∀ x y, N (x + y) ≤ N x + N y)
    (a : X) (b : ℝ) (h : ∀ t : ℝ, t * b ≤ N (t • a)) : ∃ ψ : X →ₗ[ℝ] ℝ, ψ a = b ∧ ∀ x, ψ x ≤ N x := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := by
      have e0 : N 0 ≤ 0 := by have := h1 2 (by norm_num) 0; rw [smul_zero] at this; linarith
      have e1 := h 1; have e2 := h (-1); rw [smul_zero] at e1 e2; linarith
    obtain ⟨ψ, -, hψ⟩ := exists_extension_of_le_sublinear (⟨⊥, 0⟩ : X →ₗ.[ℝ] ℝ) N h1 h2 (by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_bot] at hx; subst hx
      have := h 0; rw [smul_zero, zero_mul] at this; exact this)
    exact ⟨ψ, by rw [hb, map_zero], hψ⟩
  · obtain ⟨ψ, h3, hψ⟩ := exists_extension_of_le_sublinear (LinearPMap.mkSpanSingleton (K := ℝ) a b ha) N h1 h2 (by
      rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact (le_of_eq (LinearPMap.mkSpanSingleton'_apply a b _ t hx)).trans (h t))
    refine ⟨ψ, ?_, hψ⟩
    have h4 := h3 ⟨a, Submodule.mem_span_singleton_self a⟩
    exact h4.trans (LinearPMap.mkSpanSingleton'_apply_self a b _ _)

/-- The part of a positive functional where `a` is positive. -/
lemma exists_pos_split {φ : X →ₗ[ℝ] ℝ} (hφ : Pos φ) (a : X) :
    ∃ ψ : X →ₗ[ℝ] ℝ, Pos ψ ∧ Pos (φ - ψ) ∧ ψ a⁻ = 0 ∧ (φ - ψ) a⁺ = 0 := by
  obtain ⟨ψ, h1, h2⟩ := exists_le_sublinear (fun x => φ x⁺) (fun c hc x => by rw [smul_posPart hc.le, map_smul, smul_eq_mul])
    (fun x y => by rw [← map_add]; exact hφ.mono (posPart_add_le x y)) a (φ a⁺) (fun t => by
      rcases le_total 0 t with ht | ht
      · rw [smul_posPart ht, map_smul, smul_eq_mul]
      · exact (mul_nonpos_of_nonpos_of_nonneg ht (hφ _ (posPart_nonneg a))).trans (hφ _ (posPart_nonneg _)))
  have hp : Pos ψ := fun x hx => by
    have := h2 (-x)
    rw [map_neg, posPart_eq_zero.2 (neg_nonpos.2 hx), map_zero] at this; linarith
  have hp' : Pos (φ - ψ) := fun x hx => by
    have := h2 x
    rw [posPart_eq_self.2 hx] at this
    rw [LinearMap.sub_apply]; linarith
  have e1 := hp _ (negPart_nonneg a)
  have e2 := hp' _ (posPart_nonneg a)
  have e3 : ψ a⁺ - ψ a⁻ = ψ a := by rw [← map_sub, posPart_sub_negPart]
  rw [LinearMap.sub_apply] at e2
  exact ⟨ψ, hp, hp', by linarith, by rw [LinearMap.sub_apply]; linarith⟩

/-- `φ` behaves as a lattice homomorphism at `a`. -/
def HomAt (φ : X →ₗ[ℝ] ℝ) (a : X) : Prop := φ a⁺ = 0 ∨ φ a⁻ = 0

lemma HomAt.posPart {φ : X →ₗ[ℝ] ℝ} (hφ : Pos φ) {a : X} (h : HomAt φ a) : φ a⁺ = max (φ a) 0 := by
  have e3 : φ a⁺ - φ a⁻ = φ a := by rw [← map_sub, posPart_sub_negPart]
  have e1 := hφ _ (negPart_nonneg a)
  have e2 := hφ _ (posPart_nonneg a)
  rcases h with h | h
  · rw [max_eq_right (by linarith), h]
  · rw [max_eq_left (by linarith)]; linarith

lemma HomAt.negPart {φ : X →ₗ[ℝ] ℝ} (hφ : Pos φ) {a : X} (h : HomAt φ a) : φ a⁻ = max (-φ a) 0 := by
  have e3 : φ a⁺ - φ a⁻ = φ a := by rw [← map_sub, posPart_sub_negPart]
  have e1 := hφ _ (negPart_nonneg a)
  have e2 := hφ _ (posPart_nonneg a)
  rcases h with h | h
  · rw [max_eq_left (by linarith)]; linarith
  · rw [max_eq_right (by linarith), h]

/-- The transfer principle. -/
theorem nonneg_of_homs (A : List X) {z : X} (h : ∀ φ : X →ₗ[ℝ] ℝ, Pos φ → (∀ a ∈ A, HomAt φ a) → 0 ≤ φ z) : 0 ≤ z := by
  by_contra hz
  have key : ∃ φ : X →ₗ[ℝ] ℝ, Pos φ ∧ φ z < 0 := by
    have h0 : 0 < ‖z⁻‖ := norm_pos_iff.2 fun h => hz (negPart_eq_zero.1 h)
    obtain ⟨ψ, h1, h2⟩ := exists_le_sublinear (fun x : X => ‖x⁺‖) (fun c hc x => by
      rw [smul_posPart hc.le, norm_smul, Real.norm_of_nonneg hc.le]) (fun x y => (norm_mono (posPart_nonneg _) (posPart_add_le x y)).trans (norm_add_le _ _)) (-z) ‖z⁻‖ (fun t => by
      rcases le_total 0 t with ht | ht
      · rw [smul_posPart ht, posPart_neg, norm_smul, Real.norm_of_nonneg ht]
      · exact (mul_nonpos_of_nonpos_of_nonneg ht (norm_nonneg _)).trans (norm_nonneg _))
    refine ⟨ψ, fun x hx => ?_, ?_⟩
    · have := h2 (-x)
      rw [map_neg, posPart_eq_zero.2 (neg_nonpos.2 hx), norm_zero] at this; linarith
    · rw [map_neg] at h1; linarith
  have ind : ∀ A : List X, ∃ φ : X →ₗ[ℝ] ℝ, Pos φ ∧ φ z < 0 ∧ ∀ a ∈ A, HomAt φ a := by
    intro A
    induction A with
    | nil => obtain ⟨φ, h1, h2⟩ := key; exact ⟨φ, h1, h2, by simp⟩
    | cons a A ih =>
      obtain ⟨φ, h1, h2, h3⟩ := ih
      obtain ⟨ψ, h4, h5, h6, h7⟩ := exists_pos_split h1 a
      have hle : ∀ x, 0 ≤ x → φ x = 0 → ψ x = 0 ∧ (φ - ψ) x = 0 := fun x hx h0 => by
        have e1 := h4 x hx; have e2 := h5 x hx
        rw [LinearMap.sub_apply] at e2 ⊢
        constructor <;> linarith
      have hsum : ψ z + (φ - ψ) z = φ z := by rw [LinearMap.sub_apply]; ring
      by_cases hc : ψ z < 0
      · refine ⟨ψ, h4, hc, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact Or.inr h6
        · exact (h3 b hb).imp (fun h => (hle _ (posPart_nonneg _) h).1) fun h => (hle _ (negPart_nonneg _) h).1
      · refine ⟨φ - ψ, h5, by linarith [not_lt.1 hc], fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact Or.inl h7
        · exact (h3 b hb).imp (fun h => (hle _ (posPart_nonneg _) h).2) fun h => (hle _ (negPart_nonneg _) h).2
  obtain ⟨φ, h1, h2, h3⟩ := ind A
  exact absurd (h φ h1 h3) (not_le.2 h2)

/-! ### Disjoint sums -/

lemma inf_add_le {a b c : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : a ⊓ (b + c) ≤ a ⊓ b + a ⊓ c := by
  have h1 : a ⊓ (b + c) - b ≤ a ⊓ c := le_inf ((sub_le_self _ hb).trans inf_le_left) (sub_le_iff_le_add'.2 inf_le_right)
  rw [← sub_le_iff_le_add]
  exact le_inf ((sub_le_self _ (le_inf ha hc)).trans inf_le_left) (sub_le_comm.1 h1)

variable {ι : Type*}

lemma inf_sum_eq_zero {a : X} (ha : 0 ≤ a) {x : ι → X} (s : Finset ι) (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∀ i ∈ s, a ⊓ x i = 0) :
    a ⊓ ∑ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | insert i s hi ih =>
    have h1 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have h2 := hx i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi]
    refine le_antisymm ((inf_add_le ha h2 h1).trans ?_) (le_inf ha (add_nonneg h2 h1))
    rw [h i (Finset.mem_insert_self _ _), ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      fun j hj => h j (Finset.mem_insert_of_mem hj), add_zero]

/-- A bound for disjoint positive elements is a bound for the sum. -/
lemma sum_le_of_disjoint {x : ι → X} {w : X} (hw : 0 ≤ w) (s : Finset ι) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ⊓ x j = 0) (h : ∀ i ∈ s, x i ≤ w) : ∑ i ∈ s, x i ≤ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hw
  | insert i s hi ih =>
    have h0 : x i ⊓ ∑ j ∈ s, x j = 0 := inf_sum_eq_zero (hx i (Finset.mem_insert_self _ _)) s
      (fun j hj => hx j (Finset.mem_insert_of_mem hj)) fun j hj =>
        hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) fun h => hi (h ▸ hj)
    rw [Finset.sum_insert hi, ← inf_add_sup, h0, zero_add]
    exact sup_le (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma abs_smul_le (c : ℝ) (x : X) : |c • x| ≤ |c| • |x| := by
  have key : ∀ c : ℝ, 0 ≤ c → ∀ x : X, |c • x| ≤ c • |x| := fun c hc x =>
    abs_le'.2 ⟨smul_le_smul_of_nonneg_left (le_abs_self x) hc, by
      rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs x) hc⟩
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; exact key c hc x
  · have := key (-c) (neg_nonneg.2 hc) (-x)
    rwa [neg_smul_neg, abs_neg, ← abs_of_nonpos hc] at this

lemma abs_sum_le' (s : Finset ι) (x : ι → X) : |∑ i ∈ s, x i| ≤ ∑ i ∈ s, |x i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

end C01
