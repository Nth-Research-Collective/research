import HeadBounds
import Suffix

open scoped BigOperators
open Challenge

namespace GraphBalancing

variable {ι : Type} [Fintype ι]

/-- All LP information about one machine, before the remap. Missing
incidences have original fraction zero. -/
structure LocalLP (w x : ι → ℚ) : Prop where
  weight : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  frac : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  cost : (∑ i, w i * x i) ≤ 1
  big_budget : (∑ i, if half < w i then x i else 0) ≤ 1
  pair : ∀ i j, i ≠ j → 1 < w i + w j → x i + x j ≤ 1

theorem local_of_feasible {m n : ℕ} {g : Instance m n} {x : Fraction n}
    (hf : feasible g 1 x) (v : Fin m) : LocalLP g.weight (fractionAt g x v) := by
  rcases hf with ⟨hT, hw, hx, hl, hc, hb, hp⟩
  have hf : feasible g 1 x := ⟨hT, hw, hx, hl, hc, hb, hp⟩
  refine ⟨hw, fractionAt_range hf v, hc v, ?_, ?_⟩
  · convert hb v using 2
    rename_i i _
    have he : half < g.weight i ↔ 1 < 2 * g.weight i := by unfold half; constructor <;> intro hh <;> linarith
    simp only [he]
  · intro i j hij hw'
    by_cases hi : incident g v i
    · by_cases hj : incident g v j
      · exact hp v i j hij hi hj hw'
      · rw [incident, not_or] at hj
        simpa [fractionAt, hj.1, hj.2] using (fractionAt_range hf v i).2
    · rw [incident, not_or] at hi
      simpa [fractionAt, hi.1, hi.2] using (fractionAt_range hf v j).2

def newLen (w x : ι → ℚ) (i : ι) : ℚ := remap (w i) (x i)

def bigActive (w x : ι → ℚ) : Finset ι :=
  Finset.univ.filter fun i => half < w i ∧ 0 < newLen w x i

def mediumAtLeast (w x : ι → ℚ) (a : ℚ) : Finset ι :=
  Finset.univ.filter fun i => smallCut < w i ∧ w i ≤ half ∧ a ≤ x i

omit [Fintype ι] in
theorem card_le_of_budget (I : Finset ι) {f : ι → ℚ} {a b : ℚ} {N : ℕ}
    (ha : 0 ≤ a) (hlarge : b < ((N : ℚ) + 1) * a)
    (hmin : ∀ i ∈ I, a ≤ f i) (ht : (∑ i ∈ I, f i) ≤ b) : I.card ≤ N := by
  have he : (∑ _ ∈ I, a) ≤ ∑ i ∈ I, f i := Finset.sum_le_sum hmin
  have hs : (I.card : ℚ) * a ≤ b := by simpa using he.trans ht
  by_contra hn
  have hc : (N : ℚ) + 1 ≤ I.card := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hn)
  exact hlarge.not_ge ((mul_le_mul_of_nonneg_right hc ha).trans hs)

variable {w x : ι → ℚ}

theorem cost_subset (L : LocalLP w x) (I : Finset ι) : (∑ i ∈ I, w i * x i) ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun i _ _ => mul_nonneg (L.weight i).1 (L.frac i).1)).trans L.cost

theorem big_subset (L : LocalLP w x) {I : Finset ι} (hI : ∀ i ∈ I, half < w i) :
    (∑ i ∈ I, x i) ≤ 1 := by
  have he : (∑ i ∈ I, x i) = ∑ i ∈ I, if half < w i then x i else 0 :=
    Finset.sum_congr rfl (fun i hi => (ite_eq_left (hI i hi)).symm)
  rw [he]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun i _ _ => by split_ifs <;> simp [(L.frac i).1])).trans L.big_budget

theorem medium_cut_card (L : LocalLP w x) {a : ℚ} {N : ℕ}
    (ha : 0 ≤ a) (hN : 1 < ((N : ℚ) + 1) * (smallCut * a)) :
    (mediumAtLeast w x a).card ≤ N := by
  apply card_le_of_budget _ (mul_nonneg (by norm_num [smallCut]) ha) hN _ (cost_subset L _)
  intro i hi
  rcases (Finset.mem_filter.mp hi).2 with ⟨hw, _, hx⟩
  exact mul_le_mul hw.le hx ha (L.weight i).1

theorem medium_up_card (L : LocalLP w x) : (mediumAtLeast w x (half - s)).card ≤ 4 :=
  medium_cut_card L (by norm_num [half, s]) (by norm_num [half, s, smallCut])

theorem medium_top_card (L : LocalLP w x) : (mediumAtLeast w x (19 / 20)).card ≤ 2 :=
  medium_cut_card L (by norm_num) (by norm_num [smallCut])

theorem big_high_card (L : LocalLP w x) {I : Finset ι}
    (hI : ∀ i ∈ I, half < w i ∧ half + s < x i) : I.card ≤ 1 :=
  card_le_of_budget I (by norm_num [half, s]) (by norm_num [half, s])
    (fun i hi => (hI i hi).2.le) (big_subset L (fun i hi => (hI i hi).1))

theorem big_band_card (L : LocalLP w x) {I : Finset ι}
    (hI : ∀ i ∈ I, half < w i ∧ half - s ≤ x i) : I.card ≤ 2 :=
  card_le_of_budget I (by norm_num [half, s]) (by norm_num [half, s])
    (fun i hi => (hI i hi).2) (big_subset L (fun i hi => (hI i hi).1))

theorem medium_frac_of_heavy (L : LocalLP w x) {j i : ι} (hj : (3 / 4 : ℚ) < w j)
    (hi₀ : smallCut < w i) (hi₁ : w i ≤ half) : x i ≤ 1 - x j := by
  have hne : i ≠ j := by rintro rfl; norm_num [half] at *; linarith
  have hsum : 1 < w i + w j := by norm_num [smallCut] at *; linarith
  linarith [L.pair i j hne hsum]

def bigCost (w x : ι → ℚ) : ℚ := ∑ i ∈ bigActive w x, w i * x i

def tail (w x : ι → ℚ) : ℚ := SlotGeometry.tailCost w (newLen w x) half

theorem tail_card_budget (L : LocalLP w x) : bigCost w x + tail w x ≤ 1 +
    ((mediumAtLeast w x (19 / 20)).card : ℚ) * (1 / 40) +
    ((mediumAtLeast w x (half - s)).card : ℚ) * (kappa / 4) := by
  classical
  let U := mediumAtLeast w x (half - s)
  let B := mediumAtLeast w x (19 / 20)
  have hk : 0 ≤ kappa / 4 := by norm_num [kappa]
  have H (i : ι) : (if i ∈ bigActive w x then w i * x i else 0) +
      w i * SlotGeometry.remaining w (newLen w x) half i ≤ w i * x i +
      (if i ∈ B then 1 / 40 else 0) + (if i ∈ U then kappa / 4 else 0) := by
    by_cases hb : half < w i
    · have ht : ¬ w i ≤ half := hb.not_ge
      have hwx := mul_nonneg (L.weight i).1 (L.frac i).1
      have hB : i ∉ B := fun hi => ht (Finset.mem_filter.mp hi).2.2.1
      have hU : i ∉ U := fun hi => ht (Finset.mem_filter.mp hi).2.2.1
      rw [ite_eq_right hB, ite_eq_right hU, SlotGeometry.remaining, ite_eq_right ht]
      by_cases hi : i ∈ bigActive w x
      · rw [ite_eq_left hi]; simp
      · rw [ite_eq_right hi]; simpa using hwx
    · have hw := le_of_not_gt hb
      have hnot : i ∉ bigActive w x := by simp [bigActive, hb]
      rw [ite_eq_right hnot, zero_add, SlotGeometry.remaining, ite_eq_left hw, newLen, remap, ite_eq_right hb]
      by_cases hm : smallCut < w i
      · rw [ite_eq_left hm]
        by_cases ht : 19 / 20 ≤ x i
        · have hB : i ∈ B := by simp [B, mediumAtLeast, hm, hw, ht]
          have hu : half - s ≤ x i := by norm_num [half, s] at *; linarith
          have hU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hw, hu⟩
          have hmul := mul_le_mul_of_nonneg_left (medium_top_error (w := w i) ht) (L.weight i).1
          rw [ite_eq_left hB, ite_eq_left hU]
          norm_num [half] at hw
          linarith
        · have hB : i ∉ B := by simp [B, mediumAtLeast, ht]
          rw [ite_eq_right hB, add_zero]
          by_cases hu : half - s ≤ x i
          · have hU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hw, hu⟩
            rw [ite_eq_left hU]
            have he := medium_mid_error hm.le hw (L.frac i).1 (lt_of_not_ge ht)
            have hmul := mul_le_mul_of_nonneg_left he (L.weight i).1
            norm_num [half, kappa] at *
            linarith
          · have hU : i ∉ U := fun hi => hu (Finset.mem_filter.mp hi).2.2.2
            rw [ite_eq_right hU, add_zero]
            exact mul_le_mul_of_nonneg_left
              (medium_low_loss hm.le hw (L.frac i).1 (lt_of_not_ge hu)) (L.weight i).1
      · have hB : i ∉ B := by simp [B, mediumAtLeast, hm]
        have hU : i ∉ U := by simp [U, mediumAtLeast, hm]
        rw [ite_eq_right hm, ite_eq_right hB, ite_eq_right hU]
        simp
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => H i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at h
  change bigCost w x + tail w x ≤ _ at h
  linarith [L.cost]

theorem tail_general_budget (L : LocalLP w x) : bigCost w x + tail w x ≤ 1 + 53 / 1000 := by
  have hh := tail_card_budget L
  have hU : ((mediumAtLeast w x (half - s)).card : ℚ) ≤ 4 := by exact_mod_cast medium_up_card L
  have hB : ((mediumAtLeast w x (19 / 20)).card : ℚ) ≤ 2 := by exact_mod_cast medium_top_card L
  norm_num [kappa] at hh ⊢
  linarith

theorem tail_heavy_budget (L : LocalLP w x) {j : ι} (hj : (3 / 4 : ℚ) < w j) (hx : lo < x j) :
    bigCost w x + tail w x ≤ 1 + kappa := by
  have hB : mediumAtLeast w x (19 / 20) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi₀, hi₁, hi₂⟩ := (Finset.mem_filter.mp hi).2
    have hi₃ := medium_frac_of_heavy L hj hi₀ hi₁
    norm_num [lo, t] at hx
    linarith
  have hh := tail_card_budget L
  rw [hB] at hh
  have hU : ((mediumAtLeast w x (half - s)).card : ℚ) ≤ 4 := by exact_mod_cast medium_up_card L
  norm_num [kappa] at hh ⊢
  linarith

theorem tail_heavy_high_budget (L : LocalLP w x) {j : ι} (hj : (3 / 4 : ℚ) < w j)
    (hx : half + s < x j) : bigCost w x + tail w x ≤ 1 := by
  have hEmpty (a : ℚ) (ha : half - s ≤ a) : mediumAtLeast w x a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi₀, hi₁, hi₂⟩ := (Finset.mem_filter.mp hi).2
    have hi₃ := medium_frac_of_heavy L hj hi₀ hi₁
    norm_num [half] at *
    linarith
  have hh := tail_card_budget L
  rw [hEmpty (19 / 20) (by norm_num [half, s]), hEmpty (half - s) le_rfl] at hh
  simpa using hh

theorem big_error_sum (L : LocalLP w x) {I : Finset ι} (hI : I ⊆ bigActive w x) :
    (∑ i ∈ I, (newLen w x i / 2 - w i * x i)) ≤ kappa / 4 + s := by
  let H := I.filter fun i => half + s < x i
  let C := I.filter fun i => half - s ≤ x i
  have HK : H.card ≤ 1 := big_high_card L (fun i hi => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp (hI h₁)).2.1, h₂⟩)
  have CK : C.card ≤ 2 := big_band_card L (fun i hi => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_filter.mp (hI h₁)).2.1, h₂⟩)
  have h := Finset.sum_le_sum (s := I) (g := fun i =>
    (if half + s < x i then kappa / 4 else 0) + (if half - s ≤ x i then s / 2 else 0))
    (f := fun i => newLen w x i / 2 - w i * x i) (by
      intro i hi
      obtain ⟨hw, hy⟩ := (Finset.mem_filter.mp (hI hi)).2
      rw [newLen, remap, ite_eq_left hw] at hy ⊢
      have hb := big_upper_error hw.le (L.frac i) hy
      split_ifs at hb ⊢ <;> norm_num [s] at * <;> linarith)
  rw [Finset.sum_add_distrib] at h
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h
  have hH : (H.card : ℚ) ≤ 1 := by exact_mod_cast HK
  have hC : (C.card : ℚ) ≤ 2 := by exact_mod_cast CK
  change _ ≤ (H.card : ℚ) * (kappa / 4) + (C.card : ℚ) * (s / 2) at h
  norm_num [kappa, s] at h ⊢
  linarith

#print axioms local_of_feasible
#print axioms medium_up_card
#print axioms big_high_card
#print axioms medium_frac_of_heavy
#print axioms tail_general_budget
#print axioms tail_heavy_budget
#print axioms tail_heavy_high_budget
#print axioms big_error_sum

end GraphBalancing
