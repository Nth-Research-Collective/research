import CriticalSums

open scoped BigOperators
open SlotGeometry

namespace GraphBalancing

private theorem overhang_violation {b x Y m S F T E : ℚ} (hE : 0 ≤ E)
    (hcost : b * x + m * (1 + E - Y - S) + F + T ≤ 1)
    (hT : (Challenge.ratio - b - m) * (1 - E) < T) :
    3 / 4 - b * (1 - x) - Y / 2 + (half - m) * Y + F - m * S +
      (b + 2 * m - 7 / 4) * E < 1 / 100000000 := by
  norm_num [Challenge.ratio, half] at hT ⊢
  nlinarith only [hT, hcost, hE]

private theorem critical_many {b Y m S F E N A : ℚ}
    (hb : (9 / 10 : ℚ) < b) (hm : smallCut ≤ m) (hm' : m ≤ half)
    (hy : 2 * t < Y) (hE : 0 ≤ E) (hF : 0 ≤ F) (hN : 2 ≤ N) (hA : -s ≤ A)
    (hS : (1 + bias m) * S ≤ bias m * (1 + E - Y - N / 2) + 100 * kappa * F + 12 * s) :
    1 / 100000000 ≤ A + (half - m) * Y + F - m * S + (b + 2 * m - 7 / 4) * E := by
  let B := bias m
  let l := m / (1 + B)
  obtain ⟨hB, hB'⟩ := bias_range hm hm'
  change 0 ≤ B at hB
  change B ≤ kappa at hB'
  have hpos : 0 < 1 + B := by linarith
  have hl₀ : (245 / 1000 : ℚ) ≤ l := by
    refine (le_div_iff₀ hpos).mpr ?_
    norm_num [smallCut, kappa] at hm hB' ⊢
    linarith
  have hl : l ≤ half := by
    refine (div_le_iff₀ hpos).mpr ?_
    norm_num [half] at hm' ⊢
    linarith
  have hp : 0 ≤ l := by linarith
  have hc : l * (1 + B) = m := div_mul_cancel₀ _ hpos.ne'
  have hS' : m * S ≤ l * (B * (E - Y) + 100 * kappa * F + 12 * s) := by
    have h := mul_le_mul_of_nonneg_left (show 1 + E - Y - N / 2 ≤ E - Y by linarith) hB
    have h₁ : (1 + B) * S ≤ B * (E - Y) + 100 * kappa * F + 12 * s := by linarith
    have hh := mul_le_mul_of_nonneg_left h₁ hp
    rwa [← mul_assoc, hc] at hh
  have hY₀ : 0 ≤ Y := by norm_num [t] at hy; linarith
  have hcoef : kappa / 5 ≤ half - m + l * B := by
    have hprod := mul_le_mul_of_nonneg_right hl₀ hB
    have hBval : B = 100 * kappa * (m - smallCut) := rfl
    norm_num [kappa, half, smallCut] at hprod hBval hm' ⊢
    linarith
  have hEcoef : l * B ≤ b + 2 * m - 7 / 4 := by
    have hh := mul_le_mul hl hB' hB (by norm_num [half])
    norm_num [half, smallCut, kappa] at hh hm
    linarith
  have hFcoef : l * (100 * kappa) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hl (show 0 ≤ 100 * kappa by norm_num [kappa])
    norm_num [half, kappa] at hh ⊢
    linarith
  have hSlack := mul_le_mul_of_nonneg_right hl (show 0 ≤ 12 * s by norm_num [s])
  have hYc := mul_le_mul_of_nonneg_right hcoef hY₀
  have hEc := mul_le_mul_of_nonneg_right hEcoef hE
  have hFc := mul_le_mul_of_nonneg_right hFcoef hF
  norm_num [half, s, kappa, t] at hSlack hYc hFc hA hy hS' ⊢
  nlinarith only [hS', hSlack, hYc, hEc, hFc, hA, hy]

variable {ι : Type} [Fintype ι] {w x : ι → ℚ}

local notation "Y" => newLen w x
local notation "z" => cut w Y half
local notation "c" => cut w Y smallCut
local notation "m₁" => peak w Y 1

/-- The only case not covered by the larger suffix slack is the small
positive overhang at a heavy head. -/
theorem critical_medium_overhang (L : LocalLP w x) (hz₀ : 0 < z) (hz : z ≤ 1)
    (hb : (9 / 10 : ℚ) < peak w Y 0) (hc : 1 < c) (hE : c - 1 < 48 / 1000)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 2 ≤ k) :
    peak w Y 0 + m₁ + (∑ k ∈ K, peak w Y k) ≤ Challenge.ratio := by
  classical
  obtain ⟨j, hj, hwj⟩ := exists_big_head L hz₀
  rw [← hwj] at hb ⊢
  obtain ⟨hY, ha, hy, _, hR⟩ := heavy_head_estimates L hj hb
  have hJ := big_subset_class hj
  let I := (classActive w x).erase j
  let S := ∑ i ∈ I, (Y i - critAmount w x i)
  let F := ∑ i ∈ I, (critRate w i - m₁) * critAmount w x i
  let E := c - 1
  let A := (3 / 4 : ℚ) - w j * (1 - x j) - Y j / 2
  have he₀ : 0 ≤ E := by dsimp [E]; linarith
  have hagg : 0 ≤ F ∧ (1 + bias m₁) * S ≤
      bias m₁ * (c - Y j - (I.card : ℚ) / 2) + 100 * kappa * F + 12 * s :=
    critical_aggregate L hz hc hE.le hJ hb ha
  obtain ⟨hcut, htail⟩ := small_suffix_scaled L hz hc hR K hK
  have hcost : w j * x j + m₁ * (c - Y j - S) + F + tailCost w Y smallCut ≤ 1 :=
    critical_cost_budget L hJ
  have hm := medium_peak_range L hz hc
  have hhi := critical_head_below_top L hz hc hE.le hj hY
  by_contra! hn
  have hqt : Challenge.ratio - w j - m₁ < ∑ k ∈ K, peak w Y k := by linarith
  have hu : 0 < 2 - c := by linarith
  have hh := (mul_lt_mul_of_pos_left hqt hu).trans_le htail
  rw [mul_comm (2 - c), show (2 : ℚ) - c = 1 - E by dsimp [E]; ring] at hh
  have hcb : c = 1 + E := by dsimp [E]; ring
  rw [hcb] at hcost
  have hv : A + (half - m₁) * Y j + F - m₁ * S + (w j + 2 * m₁ - 7 / 4) * E < 1 / 100000000 :=
    overhang_violation he₀ hcost hh
  by_cases hcard : 2 ≤ I.card
  · have hn : (2 : ℚ) ≤ I.card := by exact_mod_cast hcard
    have hA := h_head_below_top (L.weight j).2 (L.frac j).2 hhi (hY ▸ (mem_bigActive.mp hj).2)
    rw [← hY] at hA
    have hs := hagg.2
    rw [hcb] at hs
    exact hv.not_ge (critical_many hb hm.1.le hm.2 hy he₀ hagg.1 hn (show -s ≤ A from hA) hs)
  · obtain ⟨i, hip, _, him⟩ := peak_witness ((by norm_num [smallCut] : 0 < smallCut).trans hm.1)
    have hw₀ : smallCut < w i := him ▸ hm.1
    have hw₁ : w i ≤ half := him ▸ hm.2
    have hnij : i ≠ j := fun eq => (mem_bigActive.mp hj).1.not_ge (eq ▸ hw₁)
    have hii : i ∈ I := Finset.mem_erase.mpr ⟨hnij, mem_classActive.mpr ⟨hw₀, hip⟩⟩
    have hI : I = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hii, fun l hl => by
      by_contra! hn
      have hpair : ({l, i} : Finset ι) ⊆ I := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hpair
      rw [Finset.card_pair hn] at hle
      exact hcard hle⟩
    have hcap := medium_frac_of_heavy L (show 3 / 4 < w j by linarith) hw₀ hw₁
    have heq := medium_len_eq (x := x) hw₀ hw₁
    have hsum := class_cut_eq L
    rw [← Finset.sum_erase_add _ Y hJ] at hsum
    change c = (∑ l ∈ I, Y l) + Y j at hsum
    rw [hI, Finset.sum_singleton] at hsum
    have hhi' : 1 - x j < hi := by norm_num [hi, lo, t] at ha ⊢; linarith
    have ha' : half + s < x j := by
      by_contra! hn
      have hp := medium_le_h_complement hw₀.le hw₁ (L.frac i).1
        (show half - s ≤ 1 - x j by norm_num [half] at hn ⊢; linarith) hhi' hcap
      rw [← heq, h_compl, ← hY] at hp
      linarith
    have hsp := h_high_head_spare (L.weight j).2 ha' hhi
    rw [← hY] at hsp
    have hA : s / 4 ≤ A := by dsimp only [A]; linarith [(L.weight j).2]
    have hS : S ≤ 0 := by
      dsimp only [S]
      rw [hI, Finset.sum_singleton, heq, critAmount, ite_eq_right hw₁.not_gt]
      have hlow : x i < half - s := by norm_num [half] at ha' ⊢; linarith
      have hl := medium_low_loss hw₀.le hw₁ (L.frac i).1 hlow
      linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hm.2) (show 0 ≤ Y j by linarith [show 0 ≤ t by norm_num [t]])
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m₁ by exact peak_nonneg ..) hS
    have h₃ := mul_nonneg (show 0 ≤ w j + 2 * m₁ - 7 / 4 by
      have hl := hm.1
      norm_num [smallCut] at hl
      linarith) he₀
    norm_num [s] at hA
    linarith only [hv, hA, h₁, h₂, h₃, hagg.1]

#print axioms critical_medium_overhang

end GraphBalancing
