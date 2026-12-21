import HeavySmallCut

open scoped BigOperators
open SlotGeometry

namespace GraphBalancing

variable {ι : Type} [Fintype ι] {w x : ι → ℚ}

def critAmount (w x : ι → ℚ) (i : ι) : ℚ := if half < w i then 2 * w i * x i else x i
def critRate (w : ι → ℚ) (i : ι) : ℚ := if half < w i then half else w i
def bandError (x : ι → ℚ) (i : ι) : ℚ := if |x i - half| ≤ s then 2 * s else 0

local notation "Y" => newLen w x
local notation "z" => cut w Y half
local notation "c" => cut w Y smallCut
local notation "m₁" => peak w Y 1
local notation "J" => classActive w x
local notation "a" => critAmount w x
local notation "p" => critRate w

omit [Fintype ι] in
theorem critical_cost (i : ι) : p i * a i = w i * x i := by
  unfold critRate critAmount
  split_ifs
  · norm_num [half]
    ring
  · rfl

theorem critical_amount_nonneg (L : LocalLP w x) (i : ι) : 0 ≤ a i := by
  unfold critAmount
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (L.weight i).1) (L.frac i).1
  · exact (L.frac i).1

theorem critical_rate_ge (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c)
    (he : c - 1 ≤ 48 / 1000) {i : ι} (hI : i ∈ J) : m₁ ≤ p i := by
  unfold critRate
  split_ifs with hw
  · exact (medium_peak_range L hz hc).2
  · exact critical_medium_weight L hz hc he (mem_classActive.mp hI).1 (le_of_not_gt hw)
      (mem_classActive.mp hI).2

theorem critical_point_error (L : LocalLP w x) {j i : ι} (hb : (9 / 10 : ℚ) < w j)
    (ha : lo < x j) (hi : i ∈ J) : Y i - a i ≤ bias (p i) * (a i - half) + bandError x i := by
  obtain ⟨hw, hy⟩ := mem_classActive.mp hi
  by_cases hbig : half < w i
  · have h := active_big_len (mem_bigActive.mpr ⟨hbig, hy⟩)
    have hl := big_critical_error hbig.le (L.frac i).1 (h ▸ hy)
    have he : bias half = kappa := by norm_num [bias, kappa, half, smallCut]
    simpa only [critAmount, critRate, hbig, ite_true, he, bandError, ← h] using hl
  · have hhalf := le_of_not_gt hbig
    have h := medium_len_eq (x := x) hw hhalf
    have hα := medium_frac_of_heavy L (show 3 / 4 < w j by linarith) hw hhalf
    have ht : x i < 19 / 20 := by norm_num [lo, t] at ha; linarith
    have hl := medium_critical_error hw.le hhalf ht (h ▸ hy)
    simpa only [critAmount, critRate, hbig, ite_false, bandError, ← h] using hl

theorem critical_band_error_sum (L : LocalLP w x) {I : Finset ι} (hI : I ⊆ J) :
    (∑ i ∈ I, bandError x i) ≤ 12 * s := by
  classical
  let C := I.filter fun i => |x i - half| ≤ s
  let H := C.filter fun i => half < w i
  let M := C.filter fun i => ¬ half < w i
  have hH : H.card ≤ 2 := by
    apply big_band_card L
    intro i hi
    obtain ⟨hC, hw⟩ := Finset.mem_filter.mp hi
    have ha := (abs_le.mp (Finset.mem_filter.mp hC).2).1
    exact ⟨hw, by linarith⟩
  have hMsub : M ⊆ mediumAtLeast w x (half - s) := by
    intro i hi
    obtain ⟨hC, hw⟩ := Finset.mem_filter.mp hi
    obtain ⟨hI', ha⟩ := Finset.mem_filter.mp hC
    have hclass := (mem_classActive.mp (hI hI')).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclass, le_of_not_gt hw, ?_⟩
    linarith [(abs_le.mp ha).1]
  have hM := (Finset.card_le_card hMsub).trans (medium_up_card L)
  have hcount : H.card + M.card = C.card := Finset.card_filter_add_card_filter_not _
  have hcast : (C.card : ℚ) ≤ 6 := by exact_mod_cast (show C.card ≤ 6 by omega)
  unfold bandError
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right hcast (show 0 ≤ 2 * s by norm_num [s])
  linarith

/-- Equation (1), with `S` the length gain and `F` the excess original cost. -/
theorem critical_aggregate [DecidableEq ι] (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c)
    (he : c - 1 ≤ 48 / 1000) {j : ι} (hj : j ∈ J) (hb : (9 / 10 : ℚ) < w j) (ha : lo < x j) :
    let I := (J).erase j
    let S := ∑ i ∈ I, (Y i - a i)
    let F := ∑ i ∈ I, (p i - m₁) * a i
    0 ≤ F ∧ (1 + bias m₁) * S ≤
      bias m₁ * (c - Y j - (I.card : ℚ) / 2) + 100 * kappa * F + 12 * s := by
  classical
  dsimp only
  let I := (J).erase j
  let S := ∑ i ∈ I, (Y i - a i)
  let F := ∑ i ∈ I, (p i - m₁) * a i
  have hrates (i : ι) (hi : i ∈ I) : m₁ ≤ p i :=
    critical_rate_ge L hz hc he (Finset.mem_of_mem_erase hi)
  have hF : 0 ≤ F := Finset.sum_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (hrates i hi)) (critical_amount_nonneg L i)
  refine ⟨hF, ?_⟩
  have hE := critical_band_error_sum L (Finset.erase_subset j J)
  have hp (i : ι) (hi : i ∈ I) : Y i - a i ≤
      bias m₁ * (a i - half) + 100 * kappa * ((p i - m₁) * a i) + bandError x i := by
    have h := critical_point_error L hb ha (Finset.mem_of_mem_erase hi)
    have hm := mul_nonneg (sub_nonneg.mpr (hrates i hi)) (show 0 ≤ half by norm_num [half])
    norm_num [bias, kappa, smallCut, half] at h hm ⊢
    nlinarith only [h, hm]
  have hs := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib (f := a), Finset.sum_const, nsmul_eq_mul] at hs
  have hc' := class_cut_eq L
  rw [← Finset.sum_erase_add _ Y hj] at hc'
  have hS : S = c - Y j - (∑ i ∈ I, a i) := by
    dsimp only [S]
    rw [Finset.sum_sub_distrib]
    linarith
  have hA : (∑ i ∈ I, a i) = c - Y j - S := by linarith
  change S ≤ bias m₁ * ((∑ i ∈ I, a i) - (I.card : ℚ) * half) + 100 * kappa * F +
    ∑ i ∈ I, bandError x i at hs
  change (1 + bias m₁) * S ≤ bias m₁ * (c - Y j - (I.card : ℚ) / 2) + 100 * kappa * F + 12 * s
  rw [hA] at hs
  norm_num [half] at hs
  linarith only [hs, hE, show S + bias m₁ * S = (1 + bias m₁) * S by ring,
    show bias m₁ * (c - Y j - S - (I.card : ℚ) * (1 / 2)) + bias m₁ * S =
      bias m₁ * (c - Y j - (I.card : ℚ) / 2) by ring]

theorem critical_cost_budget [DecidableEq ι] (L : LocalLP w x) {j : ι} (hj : j ∈ J) :
    let I := (J).erase j
    let S := ∑ i ∈ I, (Y i - a i)
    let F := ∑ i ∈ I, (p i - m₁) * a i
    w j * x j + m₁ * (c - Y j - S) + F + tailCost w Y smallCut ≤ 1 := by
  dsimp only
  let I := (J).erase j
  have hL := class_cost_budget L
  rw [← Finset.sum_erase_add _ (fun i => w i * x i) hj] at hL
  have hc := class_cut_eq L
  rw [← Finset.sum_erase_add _ Y hj] at hc
  have hc' : c - Y j = ∑ i ∈ I, Y i := by linarith
  rw [hc', Finset.sum_sub_distrib, sub_sub_cancel, Finset.mul_sum]
  have hh : (∑ i ∈ I, (m₁ * a i + (p i - m₁) * a i)) = ∑ i ∈ I, w i * x i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← critical_cost i]
    ring
  -- Associate the head cost separately before combining the two sums.
  rw [add_assoc (w j * x j), ← Finset.sum_add_distrib, hh]
  linarith

theorem critical_head_below_top (L : LocalLP w x) (hz : z ≤ 1) (hc : 1 < c)
    (hE : c - 1 ≤ 48 / 1000) {j : ι} (hj : j ∈ bigActive w x) (hY : Y j = h (x j)) :
    x j < hi := by
  classical
  by_contra! hn
  have hj1 : Y j = 1 := hY.trans (h_top hn)
  have hjle := head_length_le L hj
  have hz1 : z = 1 := by linarith
  have hm := medium_peak_range L hz hc
  obtain ⟨i, hpos, _, hwi⟩ := peak_witness ((by norm_num [smallCut] : 0 < smallCut).trans hm.1)
  have hwi₀ : smallCut < w i := hwi ▸ hm.1
  have hwi₁ : w i ≤ half := hwi ▸ hm.2
  have hij : i ≠ j := fun hh => (mem_bigActive.mp hj).1.not_ge (hh ▸ hwi₁)
  have hiJ : i ∈ J := mem_classActive.mpr ⟨hwi₀, hpos⟩
  have hjJ : j ∈ J := big_subset_class hj
  have hlen := medium_length_large hwi₀ hwi₁ hpos
  have hsum := class_cut_eq L
  rw [← Finset.sum_erase_add _ Y hjJ] at hsum
  have hle : Y i ≤ ∑ l ∈ (J).erase j, Y l := Finset.single_le_sum (fun l _ => len_nonneg L l)
    (Finset.mem_erase.mpr ⟨hij, hiJ⟩)
  linarith

#print axioms critical_band_error_sum
#print axioms critical_aggregate
#print axioms critical_cost_budget
#print axioms critical_head_below_top

end GraphBalancing
