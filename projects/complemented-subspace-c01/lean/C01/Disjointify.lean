import C01.Radem
set_option linter.all false

/-! # From disjoint elements to general positive elements -/

open Set Finset
open scoped unitInterval

noncomputable section

namespace C01

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X]

lemma sup_eq_posPart (x y : X) : x ⊔ y = (x - y)⁺ + y := by
  rw [posPart_def, sup_add, sub_add_cancel, zero_add]

lemma inf_eq_posPart (x y : X) : x ⊓ y = x - (x - y)⁺ := by
  have h := inf_add_sup x y
  rw [sup_eq_posPart] at h
  rw [eq_sub_iff_add_eq]
  have : x ⊓ y + (x - y)⁺ + y = x + y := by rw [add_assoc]; exact h
  exact add_right_cancel this

section Hom

variable {φ : X →ₗ[ℝ] ℝ} (hφ : Pos φ) {x y : X}
include hφ

lemma HomAt.sup (h : HomAt φ (x - y)) : φ (x ⊔ y) = max (φ x) (φ y) := by
  rw [sup_eq_posPart, map_add, h.posPart hφ, map_sub, max_add, sub_add_cancel, zero_add]

lemma HomAt.inf (h : HomAt φ (x - y)) : φ (x ⊓ y) = min (φ x) (φ y) := by
  rw [inf_eq_posPart, map_sub, h.posPart hφ, map_sub]
  rcases le_total (φ x) (φ y) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

end Hom

/-! ### Two elements -/

/-- The loss for one threshold. -/
lemma threshold_le {x v : X} (hx : 0 ≤ x) (hv : 0 ≤ v) {θ N : ℝ} (hθ : 0 ≤ θ) (hN : 0 ≤ N) {a : X} (ha : a = x - v - θ • (x ⊔ v)) :
    x ⊔ v ≤ x ⊓ N • a⁺ + v ⊓ N • a⁻ + θ • (x ⊔ v) + ((x ⊔ v) - N • (a⁺ + a⁻))⁺ := by
  rw [← sub_nonneg]
  refine nonneg_of_homs [x - v, a, x - N • a⁺, v - N • a⁻, (x ⊔ v) - N • (a⁺ + a⁻)] fun φ hφ h => ?_
  have h1 := h (x - v) (by simp)
  have h2 := h a (by simp)
  have h3 := h (x - N • a⁺) (by simp)
  have h4 := h (v - N • a⁻) (by simp)
  have h5 := h ((x ⊔ v) - N • (a⁺ + a⁻)) (by simp)
  have hX := hφ x hx; have hV := hφ v hv
  have hae : φ a = φ x - φ v - θ * max (φ x) (φ v) := by
    rw [ha, map_sub, map_sub, map_smul, h1.sup hφ, smul_eq_mul]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, h1.sup hφ, h3.inf hφ, h4.inf hφ, h5.posPart hφ, h2.posPart hφ, h2.negPart hφ]
  generalize φ a = A at *
  generalize φ x = p at *
  generalize φ v = q at *
  have hE : 0 ≤ θ * max p q := mul_nonneg hθ (hX.trans (le_max_left _ _))
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA, max_eq_right (by linarith : -A ≤ 0), mul_zero, add_zero, min_eq_right hV]
    have hpq : max p q = p := max_eq_left (by linarith)
    rw [hpq] at hE ⊢
    rcases le_total p (N * A) with h | h
    · rw [min_eq_left h]; linarith [le_max_right (p - N * A) 0]
    · rw [min_eq_right h]; linarith [le_max_left (p - N * A) 0]
  · rw [max_eq_right hA, max_eq_left (by linarith : 0 ≤ -A), mul_zero, zero_add, min_eq_right hX]
    have hpq : max p q ≤ q + θ * max p q := max_le (by linarith) (by linarith)
    rcases le_total q (N * -A) with h | h
    · rw [min_eq_left h]; linarith [le_max_right (max p q - N * -A) 0]
    · rw [min_eq_right h]; linarith [le_max_left (max p q - N * -A) 0]

/-- The losses at separated thresholds are supported on disjoint sets. -/
lemma thresholds_sum_le {x v : X} (hx : 0 ≤ x) (hv : 0 ≤ v) (M : ℕ) (θ : ℕ → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hsep : ∀ j k, j ≠ k → 2 ≤ N * |θ j - θ k|) {a : ℕ → X} (ha : ∀ j, a j = x - v - θ j • (x ⊔ v)) :
    ∑ j ∈ Finset.range M, ((x ⊔ v) - N • ((a j)⁺ + (a j)⁻))⁺ ≤ x ⊔ v := by
  rw [← sub_nonneg]
  refine nonneg_of_homs ([x - v] ++ (List.range M).map a ++ (List.range M).map fun j => (x ⊔ v) - N • ((a j)⁺ + (a j)⁻))
    fun φ hφ h => ?_
  have h1 := h (x - v) (by simp)
  have h2 : ∀ j ∈ Finset.range M, HomAt φ (a j) := fun j hj => h (a j) (by
    have := Finset.mem_range.1 hj; simp only [List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inr ⟨j, this, rfl⟩))
  have h3 : ∀ j ∈ Finset.range M, HomAt φ ((x ⊔ v) - N • ((a j)⁺ + (a j)⁻)) := fun j hj => h _ (by
    have := Finset.mem_range.1 hj; simp only [List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨j, this, rfl⟩)
  have hE : 0 ≤ φ (x ⊔ v) := hφ _ (hx.trans le_sup_left)
  set E := φ (x ⊔ v) with hEdef
  have h4 : ∀ j ∈ Finset.range M, φ ((x ⊔ v) - N • ((a j)⁺ + (a j)⁻))⁺ = max (E - N * |φ x - φ v - θ j * E|) 0 := fun j hj => by
    rw [(h3 j hj).posPart hφ, map_sub, map_smul, map_add, (h2 j hj).posPart hφ, (h2 j hj).negPart hφ, smul_eq_mul]
    have : φ (a j) = φ x - φ v - θ j * E := by rw [ha, map_sub, map_sub, map_smul, smul_eq_mul]
    rw [this]
    congr 3
    rcases le_total 0 (φ x - φ v - θ j * E) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  rw [map_sub, map_sum, Finset.sum_congr rfl h4, sub_nonneg]
  by_cases hex : ∃ j ∈ Finset.range M, 0 < E - N * |φ x - φ v - θ j * E|
  · obtain ⟨j, hj, hpos⟩ := hex
    rw [Finset.sum_eq_single_of_mem j hj fun k _ hkj => ?_]
    · exact max_le (by linarith [mul_nonneg hN (abs_nonneg (φ x - φ v - θ j * E))]) hE
    · refine max_eq_right ?_
      by_contra h6
      have h7 := hsep j k (Ne.symm hkj)
      have h8 : |θ j - θ k| * E ≤ |φ x - φ v - θ j * E| + |φ x - φ v - θ k * E| := by
        rw [← abs_of_nonneg hE, ← abs_mul, abs_of_nonneg hE]
        have := abs_sub (φ x - φ v - θ k * E) (φ x - φ v - θ j * E)
        rw [show φ x - φ v - θ k * E - (φ x - φ v - θ j * E) = (θ j - θ k) * E by ring] at this
        linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hN
      have h10 := mul_le_mul_of_nonneg_right h7 hE
      nlinarith [not_le.1 h6]
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj => max_eq_right (hex j hj)]; exact hE

lemma smul_disjoint (a : X) {N : ℝ} (hN : 0 ≤ N) : (N • a⁺) ⊓ (N • a⁻) = 0 := by
  rw [← smul_posPart hN, ← posPart_neg a, ← smul_posPart hN, smul_neg, posPart_neg]
  exact posPart_inf_negPart_eq_zero _

/-- Two positive elements can be cut to disjoint ones with a small loss of the norm of the supremum. -/
theorem exists_disjoint_pair {x v w : X} (hx : 0 ≤ x) (hv : 0 ≤ v) (hw : 0 ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' v' : X, 0 ≤ x' ∧ x' ≤ x ∧ 0 ≤ v' ∧ v' ≤ v ∧ x' ⊓ v' = 0 ∧ ‖w ⊔ (x ⊔ v)‖ ≤ ‖w ⊔ (x' + v')‖ + ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ‖x ⊔ v‖ / ε)
  let M : ℕ := m + 1
  have hM : (0 : ℝ) < M := by positivity
  let θ : ℕ → ℝ := fun j => (j + 1) / M ^ 2
  let N : ℝ := 2 * M ^ 2
  have hN : 0 ≤ N := by positivity
  let a : ℕ → X := fun j => x - v - θ j • (x ⊔ v)
  have he : 0 ≤ x ⊔ v := hx.trans le_sup_left
  let z : ℕ → X := fun j => x ⊓ N • (a j)⁺ + v ⊓ N • (a j)⁻
  let β : ℕ → X := fun j => ((x ⊔ v) - N • ((a j)⁺ + (a j)⁻))⁺
  have hz : ∀ j, 0 ≤ z j := fun j => add_nonneg (le_inf hx (smul_nonneg hN (posPart_nonneg _)))
    (le_inf hv (smul_nonneg hN (negPart_nonneg _)))
  have h1 : ∀ j ∈ Finset.range M, w ⊔ (x ⊔ v) ≤ w ⊔ z j + (1 / (M : ℝ)) • (x ⊔ v) + β j := fun j hj => by
    have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.1 hj
    have hθ0 : 0 ≤ θ j := by positivity
    have hθ : θ j ≤ 1 / M := by
      rw [div_le_div_iff₀ (by positivity) hM]; nlinarith
    have h2 := threshold_le hx hv hθ0 hN (a := a j) rfl
    have h3 : 0 ≤ (1 / (M : ℝ)) • (x ⊔ v) := smul_nonneg (by positivity) he
    refine sup_le ?_ ?_
    · rw [add_assoc]; exact le_add_of_le_of_nonneg le_sup_left (add_nonneg h3 (posPart_nonneg _))
    · exact h2.trans (add_le_add (add_le_add le_sup_right (smul_le_smul_of_nonneg_right hθ he)) le_rfl)
  have h2 : (M : ℝ) • (w ⊔ (x ⊔ v)) ≤ ∑ j ∈ Finset.range M, w ⊔ z j + (2 : ℝ) • (x ⊔ v) := by
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hM.ne', one_smul] at h3
    have h4 : ∑ j ∈ Finset.range M, β j ≤ x ⊔ v := thresholds_sum_le hx hv M θ hN (fun j k hjk => by
      have h5 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
        have : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hjk))
        exact_mod_cast this
      have h6 : θ j - θ k = ((j : ℝ) - k) / M ^ 2 := by simp only [θ]; ring
      rw [h6, abs_div, abs_of_pos (show (0 : ℝ) < M ^ 2 by positivity)]
      simp only [N]
      rw [mul_assoc, mul_div_cancel₀ _ (show ((M : ℝ) ^ 2) ≠ 0 by positivity)]
      linarith) fun j => rfl
    refine h3.trans ?_
    rw [add_assoc, two_smul]
    exact add_le_add le_rfl (add_le_add le_rfl h4)
  have h3 : ∑ j ∈ Finset.range M, ‖w ⊔ (x ⊔ v)‖ ≤ ∑ j ∈ Finset.range M, (‖w ⊔ z j‖ + 2 * ‖x ⊔ v‖ / M) := by
    have h4 := norm_mono (smul_nonneg hM.le (hw.trans le_sup_left)) h2
    rw [norm_smul, Real.norm_of_nonneg hM.le] at h4
    have h5 := (norm_add_le _ _).trans (add_le_add (norm_sum_le (Finset.range M) fun j => w ⊔ z j) (le_of_eq (norm_smul (2 : ℝ) (x ⊔ v))))
    rw [Real.norm_of_nonneg (by norm_num)] at h5
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hM.ne']
    exact h4.trans h5
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero m)) h3
  refine ⟨x ⊓ N • (a j)⁺, v ⊓ N • (a j)⁻, le_inf hx (smul_nonneg hN (posPart_nonneg _)), inf_le_left,
    le_inf hv (smul_nonneg hN (negPart_nonneg _)), inf_le_left, ?_, hj.trans (add_le_add le_rfl ?_)⟩
  · exact le_antisymm ((inf_le_inf inf_le_right inf_le_right).trans (smul_disjoint _ hN).le)
      (le_inf (le_inf hx (smul_nonneg hN (posPart_nonneg _))) (le_inf hv (smul_nonneg hN (negPart_nonneg _))))
  · rw [div_lt_iff₀ hε] at hm
    rw [div_le_iff₀ hM]
    have : (m : ℝ) ≤ M := by simp [M]
    nlinarith

/-! ### Finitely many elements -/

/-- The supremum of a list, with zero. -/
def sup0 (l : List X) : X := l.foldr (· ⊔ ·) 0

@[simp] lemma sup0_nil : sup0 ([] : List X) = 0 := rfl
@[simp] lemma sup0_cons (x : X) (l : List X) : sup0 (x :: l) = x ⊔ sup0 l := rfl

lemma sup0_le {l : List X} {z : X} : sup0 l ≤ z ↔ 0 ≤ z ∧ ∀ x ∈ l, x ≤ z := by
  induction l with
  | nil => simp
  | cons x l ih => rw [sup0_cons, sup_le_iff, ih]; simp only [List.mem_cons, forall_eq_or_imp]; tauto

lemma inf_listSum_le {c : X} (hc : 0 ≤ c) (l : List X) (h : ∀ b ∈ l, 0 ≤ b) : c ⊓ l.sum ≤ (l.map (· ⊓ c)).sum := by
  induction l with
  | nil => simpa using hc
  | cons b l ih =>
    have h1 : 0 ≤ l.sum := List.sum_nonneg fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    refine (inf_add_le hc (h b List.mem_cons_self) h1).trans (add_le_add (le_of_eq (inf_comm _ _)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))

lemma exists_disjoint_list (l : List X) : (∀ x ∈ l, 0 ≤ x ∧ ‖x‖ ≤ 1) → ∀ w : X, 0 ≤ w → ∀ ε : ℝ, 0 < ε →
    ∃ y : List X, y.Pairwise (fun a b => a ⊓ b = 0) ∧ (∀ b ∈ y, 0 ≤ b ∧ ‖b‖ ≤ 1) ∧ ‖w ⊔ sup0 l‖ ≤ ‖w ⊔ y.sum‖ + ε := by
  induction l with
  | nil => exact fun _ w _ ε hε => ⟨[], List.Pairwise.nil, by simp, by simp [hε.le]⟩
  | cons x l ih =>
    intro h w hw ε hε
    have hx := h x List.mem_cons_self
    obtain ⟨y, hy1, hy2, hy3⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (w ⊔ x) (hw.trans le_sup_left) (ε / 2) (by positivity)
    have hv : 0 ≤ y.sum := List.sum_nonneg fun b hb => (hy2 b hb).1
    obtain ⟨x', v', h1, h2, h3, h4, h5, h6⟩ := exists_disjoint_pair hx.1 hv hw (show 0 < ε / 2 by positivity)
    refine ⟨x' :: y.map (· ⊓ v'), List.pairwise_cons.2 ⟨fun b hb => ?_, ?_⟩, fun b hb => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact le_antisymm ((inf_le_inf le_rfl inf_le_right).trans h5.le) (le_inf h1 (le_inf (hy2 c hc).1 h3))
    · rw [List.pairwise_map]
      refine hy1.imp_of_mem fun {b c} hb hc hbc => ?_
      exact le_antisymm ((inf_le_inf inf_le_left inf_le_left).trans hbc.le) (le_inf (le_inf (hy2 b hb).1 h3) (le_inf (hy2 c hc).1 h3))
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨h1, (norm_mono h1 h2).trans hx.2⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        exact ⟨le_inf (hy2 c hc).1 h3, (norm_mono (le_inf (hy2 c hc).1 h3) inf_le_left).trans (hy2 c hc).2⟩
    · have h7 : v' ≤ (y.map (· ⊓ v')).sum := by
        have := inf_listSum_le h3 y fun b hb => (hy2 b hb).1
        rwa [inf_eq_left.2 h4] at this
      have h8 : ‖w ⊔ (x' + v')‖ ≤ ‖w ⊔ (x' :: y.map (· ⊓ v')).sum‖ :=
        norm_mono (hw.trans le_sup_left) (sup_le_sup le_rfl (by rw [List.sum_cons]; exact add_le_add le_rfl h7))
      rw [sup0_cons, ← sup_assoc]
      rw [← sup_assoc] at h6
      linarith

/-- The upper estimate for general positive elements. -/
theorem norm_sup0_le (S : C(I, ℝ) →L[ℝ] X) (T : X →L[ℝ] C(I, ℝ)) (hST : ∀ x, S (T x) = x) (l : List X)
    (h : ∀ x ∈ l, 0 ≤ x ∧ ‖x‖ ≤ 1) : ‖sup0 l‖ ≤ upC S T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, h1, h2, h3⟩ := exists_disjoint_list l h 0 le_rfl ε hε
  have h4 : 0 ≤ sup0 l := (sup0_le.1 le_rfl).1
  rw [sup_eq_right.2 h4, sup_eq_right.2 (List.sum_nonneg fun b hb => (h2 b hb).1)] at h3
  refine h3.trans (add_le_add ?_ le_rfl)
  have h5 : y.sum = ∑ i : Fin y.length, y.get i := by simp
  rw [h5]
  refine norm_sum_disjoint_le S T hST Finset.univ (fun i _ => (h2 _ (List.get_mem _ _)).1) (fun i _ j _ hij => ?_)
    fun i _ => (h2 _ (List.get_mem _ _)).2
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact List.pairwise_iff_get.1 h1 i j hij
  · rw [inf_comm]; exact List.pairwise_iff_get.1 h1 j i hij

end C01
