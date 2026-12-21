import LocalLP

open scoped BigOperators
open SlotGeometry

namespace GraphBalancing

variable {ι : Type} [Fintype ι] {w x : ι → ℚ}

local notation "I" => bigActive w x
local notation "y" => newLen w x
local notation "z" => cut w y half

theorem mem_bigActive {i : ι} : i ∈ I ↔ half < w i ∧ 0 < y i := by simp [bigActive]

theorem len_nonneg (L : LocalLP w x) (i : ι) : 0 ≤ y i := (remap_range (L.frac i)).1

theorem active_big_len {i : ι} (hi : i ∈ I) : y i = big (w i) (x i) :=
  ite_eq_left (mem_bigActive.mp hi).1

theorem big_cut_eq (L : LocalLP w x) : z = ∑ i ∈ I, y i := by
  rw [cut, bigActive, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hw : half < w i
  · simp only [hw, true_and, ite_true]
    by_cases hp : 0 < y i
    · simp [hp]
    · simp [(len_nonneg L i).antisymm' (le_of_not_gt hp)]
  · simp [hw]

private theorem amount (L : LocalLP w x) {S : Finset ι} (hS : S ⊆ I) :
    (∑ i ∈ S, x i) ≤ 1 := big_subset L fun _ hi => (mem_bigActive.mp (hS hi)).1

private theorem posFrac {i : ι} (hi : i ∈ I) : kappa / 4 < x i :=
  big_pos_fraction (mem_bigActive.mp hi).1.le ((active_big_len hi) ▸ (mem_bigActive.mp hi).2)

private theorem lowLoss {i : ι} (hi : i ∈ I) (hx : x i < half - s) :
    y i ≤ x i - kappa * (half - x i) := by
  rw [active_big_len hi]
  exact big_low_loss (mem_bigActive.mp hi).1.le hx
    ((active_big_len hi) ▸ (mem_bigActive.mp hi).2)

private theorem frac_pair (L : LocalLP w x) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    x i + x j ≤ 1 := by
  classical
  have hs := amount L (S := {i, j}) (by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption)
  simpa [hne] using hs

private theorem frac_triple (L : LocalLP w x) {i j l : ι} (hi : i ∈ I) (hj : j ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : x i + x j + x l ≤ 1 := by
  classical
  have hs := amount L (S := {i, j, l}) (by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption)
  have he : i ∉ ({j, l} : Finset ι) := by simp [hij, hil]
  rw [Finset.sum_insert he, Finset.sum_pair hjl] at hs
  linarith

theorem high_of_cut_gt_one (L : LocalLP w x) (hz : 1 < z) : ∃ j ∈ I, half + s < x j := by
  classical
  by_contra! hno
  rw [big_cut_eq L] at hz
  have hhalf (i : ι) (hi : i ∈ I) : y i ≤ half := by
    by_cases hc : half - s ≤ x i
    · rw [active_big_len hi, big_central (mem_bigActive.mp hi).1.le hc (hno i hi)]
    · have hh := lowLoss hi (lt_of_not_ge hc)
      norm_num [half, kappa, s] at *
      linarith
  have hcount : 2 < (I).card := by
    have hy : (∑ i ∈ I, y i) ≤ ((I).card : ℚ) * half := by
      simpa using Finset.sum_le_sum hhalf
    by_contra! hc
    have hc' : ((I).card : ℚ) ≤ 2 := by exact_mod_cast hc
    norm_num [half] at hy
    linarith
  have hb := amount L (S := I) (fun _ hi => hi)
  by_cases hsome : ∃ j ∈ I, half - s ≤ x j
  · obtain ⟨j, hj, hc⟩ := hsome
    let J := (I).erase j
    have hJ : 1 < J.card := by
      have h := Finset.card_erase_add_one hj
      change J.card + 1 = (I).card at h
      omega
    have hlow (i : ι) (hi : i ∈ J) : y i ≤ x i - s := by
      obtain ⟨l, hl, hli⟩ := Finset.exists_mem_ne (s := J) hJ i
      have hi' := Finset.mem_erase.mp hi
      have hl' := Finset.mem_erase.mp hl
      have ht := frac_triple L hj hi'.2 hl'.2 hi'.1.symm hl'.1.symm hli.symm
      have hf := posFrac hl'.2
      have hx : x i < half - s := by norm_num [half, s, kappa] at *; linarith
      have hy := lowLoss hi'.2 hx
      norm_num [half, s, kappa] at *
      linarith
    obtain ⟨i, hi⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
    have hs := Finset.sum_le_sum (s := J.erase i) (fun l hl => (hlow l (Finset.mem_of_mem_erase hl)).trans
      (sub_le_self _ (by norm_num [s])))
    have hsum : (∑ l ∈ J, y l) ≤ (∑ l ∈ J, x l) - s := by
      have ht : (∑ l ∈ J.erase i, y l) ≤ ∑ l ∈ J.erase i, x l := hs
      rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ x hi]
      linarith [hlow i hi]
    rw [← Finset.sum_erase_add _ _ hj] at hz
    rw [← Finset.sum_erase_add _ _ hj] at hb
    change 1 < (∑ l ∈ J, y l) + y j at hz
    change (∑ l ∈ J, x l) + x j ≤ 1 at hb
    linarith [hhalf j hj]
  · push Not at hsome
    have hy := Finset.sum_le_sum (s := I) fun i hi => (lowLoss hi (hsome i hi)).trans
      (sub_le_self _ (mul_nonneg (by norm_num [kappa]) (by linarith [hsome i hi, show 0 ≤ s by norm_num [s]])))
    linarith

private theorem other_low (L : LocalLP w x) {j i : ι} (hj : j ∈ I) (ha : half + s < x j)
    (hi : i ∈ I) (hne : i ≠ j) : x i < half - s := by
  have hp := frac_pair L hi hj hne
  norm_num [half] at *
  linarith

private theorem erase_length_le [DecidableEq ι] (L : LocalLP w x) {j : ι} (hj : j ∈ I) (ha : half + s < x j)
    {S : Finset ι} (hS : S ⊆ (I).erase j) : (∑ i ∈ S, y i) ≤ ∑ i ∈ S, x i := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp (hS hi)
  have hlo := other_low L hj ha hi' hne
  exact (lowLoss hi' hlo).trans (sub_le_self _ (mul_nonneg (by norm_num [kappa])
    (by linarith [show 0 ≤ s by norm_num [s]])))

private theorem with_two (L : LocalLP w x) {j i : ι} (hj : j ∈ I) (ha : half + s < x j)
    (hi : i ∈ I) (hne : i ≠ j) {c : ℚ} (hc : 1 ≤ c) :
    z ≤ y j + y i + c * (1 - x j - x i) := by
  classical
  let J := (I).erase j
  let K := J.erase i
  have hi' : i ∈ J := Finset.mem_erase.mpr ⟨hne, hi⟩
  have hs := erase_length_le L hj ha (S := K) (fun _ h => Finset.mem_of_mem_erase h)
  have hx := amount L (S := I) (fun _ h => h)
  rw [← Finset.sum_erase_add _ x hj, ← Finset.sum_erase_add _ x hi'] at hx
  have hc0 : 0 ≤ c := by linarith
  have hm := mul_le_mul_of_nonneg_left (show (∑ l ∈ K, x l) ≤ 1 - x j - x i by linarith) hc0
  have hs0 : 0 ≤ ∑ l ∈ K, x l := Finset.sum_nonneg fun l _ => (L.frac l).1
  have hu := mul_le_mul_of_nonneg_right hc hs0
  rw [big_cut_eq L, ← Finset.sum_erase_add _ y hj, ← Finset.sum_erase_add _ y hi']
  linarith

theorem other_big_eq_cap (L : LocalLP w x) (hz : 1 < z)
    {j i : ι} (hj : j ∈ I) (ha : half + s < x j) (hi : i ∈ I) (hne : i ≠ j) :
    y i = 1 - 2 * w i * (1 - x i) - kappa * (half - x i) := by
  have hlo := other_low L hj ha hi hne
  have hx₀ : ¬ half ≤ x i := by linarith [show 0 ≤ s by norm_num [s]]
  have hji := frac_pair L hi hj hne
  have hh : half ≤ x j := by linarith [show 0 ≤ s by norm_num [s]]
  rw [active_big_len hi, big, ite_eq_right hx₀]
  apply max_eq_right
  by_contra! hn
  have hyi : y i = h (x i) := by rw [active_big_len hi, big, ite_eq_right hx₀, max_eq_left hn.le]
  have hxlo := (h_active (hyi ▸ (mem_bigActive.mp hi).2)).1
  have htop : x j < GraphBalancing.hi := by norm_num [GraphBalancing.hi, lo] at *; linarith
  have hhy := (big_le_h (w := w j) hh).trans_eq (h_high_slope ha htop)
  rw [← active_big_len hj] at hhy
  have hlow : y i = 2 * x i - half + s / 2 := by rw [hyi]; simp [h, hxlo.not_ge, hlo]
  have hsum := with_two L hj ha hi hne (c := 2) (by norm_num)
  norm_num [half] at hhy hlow
  linarith only [hhy, hlow, hsum, hz]

theorem high_has_largest_weight (L : LocalLP w x) (hz : 1 < z)
    {j i : ι} (hj : j ∈ I) (ha : half + s < x j) (hi : i ∈ I) (hne : i ≠ j) : w i < w j := by
  have h₂ : 1 ≤ 2 * w i := by have := (mem_bigActive.mp hi).1; norm_num [half] at *; linarith
  have hs := with_two L hj ha hi hne h₂
  have hp := frac_pair L hi hj hne
  have hh : half ≤ x j := by linarith [show 0 ≤ s by norm_num [s]]
  have hcap := big_le_cap (w := w j) hh
  rw [← active_big_len hj] at hcap
  rw [other_big_eq_cap L hz hj ha hi hne] at hs
  by_contra! hn
  have hm := mul_nonneg (sub_nonneg.mpr (show w j ≤ w i from hn)) (L.frac j).1
  norm_num [half, kappa] at hs hcap hz
  nlinarith only [hs, hp, hcap, hm, hz]

theorem big_cut_overhang (L : LocalLP w x) {j : ι} (hj : j ∈ I) (ha : half + s < x j) :
    z - 1 ≤ 1 / 4 + t := by
  classical
  have hh : half ≤ x j := by linarith [show 0 ≤ s by norm_num [s]]
  have hy := big_high_excess (w := w j) hh
  rw [← active_big_len hj] at hy
  have hx := amount L (S := I) (fun _ h => h)
  rw [← Finset.sum_erase_add _ x hj] at hx
  have hs := erase_length_le L hj ha (S := (I).erase j) (fun _ h => h)
  rw [big_cut_eq L, ← Finset.sum_erase_add _ y hj]
  linarith

theorem big_cost_of_second (L : LocalLP w x) (hz : 1 < z) {j i : ι} (hj : j ∈ I)
    (ha : half + s < x j) (hi : i ∈ I) (hne : i ≠ j) :
    w j * x j + (z - y j) / 2 + w i - half + kappa / 2 * (x j - half) ≤ bigCost w x := by
  classical
  let J := (I).erase j
  let K := J.erase i
  have hi' : i ∈ J := Finset.mem_erase.mpr ⟨hne, hi⟩
  have hK : K ⊆ (I).erase j := fun _ h => Finset.mem_of_mem_erase h
  have hcharge : (∑ l ∈ K, y l) / 2 ≤ ∑ l ∈ K, w l * x l := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    obtain ⟨hne', hl'⟩ := Finset.mem_erase.mp (hK hl)
    have ho := other_low L hj ha hl' hne'
    have hh := lowLoss hl' ho
    have hw := (mem_bigActive.mp hl').1
    have hm := mul_nonneg (sub_nonneg.mpr hw.le) (L.frac l).1
    have hk := mul_nonneg (show 0 ≤ kappa by norm_num [kappa])
      (show 0 ≤ half - x l by linarith [show 0 ≤ s by norm_num [s]])
    norm_num [half] at *
    linarith
  have hx := frac_pair L hi hj hne
  have hk := mul_nonneg (show 0 ≤ kappa by norm_num [kappa]) (show 0 ≤ 1 - x i - x j by linarith)
  rw [big_cut_eq L, ← Finset.sum_erase_add _ y hj, ← Finset.sum_erase_add _ y hi',
    bigCost, ← Finset.sum_erase_add _ (fun l => w l * x l) hj,
    ← Finset.sum_erase_add _ (fun l => w l * x l) hi', other_big_eq_cap L hz hj ha hi hne]
  norm_num [half] at *
  linarith

private theorem high_spare {b a Y : ℚ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (ha : half + s < a) (hY : Y ≤ h a) :
    (1 - b) / 4 + s / 4 ≤ 3 / 4 - b * (1 - a) - Y / 2 + kappa / 2 * (a - half) := by
  by_cases ht : a < hi
  · rw [h_high_slope ha ht] at hY
    have hm := mul_nonneg (sub_nonneg.mpr hb₁) (show 0 ≤ 3 / 4 - a by
      norm_num [hi, t] at ht; linarith)
    norm_num [half, s, kappa] at ha hY ⊢
    nlinarith only [hm, ha, hY]
  · have htop := le_of_not_gt ht
    rw [h_top htop] at hY
    have hm := mul_nonneg hb (show 0 ≤ a - hi by linarith)
    norm_num [hi, t, s, half, kappa] at hm htop ⊢
    nlinarith only [hm, htop, hY, hb₁]

private theorem two_slot_arithmetic {b a Y m d P R T : ℚ}
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (ha : half + s < a) (hY : Y ≤ h a)
    (hm : half < m) (hd : 0 ≤ d) (hd' : d ≤ 1 / 4 + t)
    (hc : b * a + (1 + d - Y) / 2 + m - half + kappa / 2 * (a - half) ≤ P)
    (hR : P + R ≤ 1 + 53 / 1000) (hRh : 3 / 4 < b → P + R ≤ 1)
    (hT : (1 - d) * T ≤ R) : b + m + T ≤ Challenge.ratio := by
  have hsp := high_spare hb hb₁ ha hY
  have hmd := mul_nonneg (sub_nonneg.mpr hm.le) hd
  have hg : R ≤ (Challenge.ratio - b - m) * (1 - d) := by
    by_cases hw : 3 / 4 < b
    · have hbd := mul_nonneg (sub_nonneg.mpr hw.le) hd
      have hl := hRh hw
      norm_num [Challenge.ratio, half, kappa, s] at hc hmd hsp ⊢
      nlinarith only [hc, hmd, hsp, hbd, hl, hb₁, hd]
    · have hbd := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hw)) (sub_nonneg.mpr hd')
      norm_num [Challenge.ratio, half, kappa, s, t] at hc hmd hsp hbd hd' ⊢
      nlinarith only [hc, hmd, hsp, hbd, hR, hb, hd]
  have hd₁ : 0 < 1 - d := by norm_num [t] at hd'; linarith
  by_contra! hn
  have ht := mul_lt_mul_of_pos_right (show Challenge.ratio - b - m < T by linarith) hd₁
  exact ht.not_ge (by simpa only [mul_comm T] using hT.trans hg)

/-- The complete local load bound when the big jobs reach slot 1 (zero-based). -/
theorem two_big_slots (L : LocalLP w x) (hz : 1 < z) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 2 ≤ k) :
    peak w y 0 + peak w y 1 + (∑ k ∈ K, peak w y k) ≤ Challenge.ratio := by
  obtain ⟨j, hj, ha⟩ := high_of_cut_gt_one L hz
  have hwj := (mem_bigActive.mp hj).1
  have hy := len_nonneg L
  have hb : peak w y 0 = w j := by
    apply le_antisymm
    · apply peak_le (L.weight j).1
      intro i hpos _
      by_cases h : i = j
      · simp [h]
      · by_cases hw : half < w i
        · exact (high_has_largest_weight L hz hj ha (mem_bigActive.mpr ⟨hw, hpos⟩) h).le
        · exact (le_of_not_gt hw).trans hwj.le
    · have hpos := (mem_bigActive.mp hj).2
      apply le_peak hpos
      have hmass : y j ≤ mass w y (w j) := by
        unfold mass
        simpa using (Finset.single_le_sum
          (f := fun i => if w j ≤ w i then y i else 0)
          (fun i _ => by split_ifs <;> simp [hy i]) (Finset.mem_univ j))
      simpa using hpos.trans_le hmass
  have hm : half < peak w y 1 :=
    (cut_iff hy (b := half) (by norm_num [half])).mpr (by simpa using hz)
  have hm₀ : 0 < peak w y 1 := (by norm_num [half] : 0 < half).trans hm
  obtain ⟨i, hip, him, he⟩ := peak_witness hm₀
  have hi : i ∈ I := mem_bigActive.mpr ⟨he ▸ hm, hip⟩
  have hij : i ≠ j := by
    intro hEq
    subst i
    have hmass : mass w y (w j) = y j := by
      classical
      unfold mass
      rw [Finset.sum_eq_single j]
      · simp
      · intro l hl hne
        split_ifs with hw
        · by_contra h0
          have hpos : 0 < y l := lt_of_le_of_ne (hy l) (Ne.symm h0)
          have hl' : l ∈ I := mem_bigActive.mpr ⟨hwj.trans_le hw, hpos⟩
          exact (high_has_largest_weight L hz hj ha hl' hne).not_ge hw
        · rfl
      · simp
    rw [hmass] at him
    have hle : y j ≤ 1 := (remap_range (L.frac j)).2
    exact hle.not_gt (by simpa using him)
  have hd := big_cut_overhang L hj ha
  have hcc := big_cost_of_second L hz hj ha hi hij
  have hcap := big_le_h (w := w j) (show half ≤ x j by linarith [show 0 ≤ s by norm_num [s]])
  rw [← active_big_len hj] at hcap
  rw [hb, ← he]
  refine two_slot_arithmetic (L.weight j).1 (L.weight j).2 ha hcap
    (mem_bigActive.mp hi).1 (d := z - 1) (by linarith) hd ?_
    (tail_general_budget L) (fun hw => tail_heavy_high_budget L hw ha) ?_
  · convert hcc using 1
    ring
  · have hscaled := suffix_scaled (fun l => (L.weight l).1) hy hK (by norm_num [half])
      (show z ≤ ((2 : ℕ) : ℚ) by norm_num [t] at hd ⊢; linarith)
      (show ((2 : ℕ) : ℚ) - z ≤ 1 by norm_num; linarith)
    change (1 - (z - 1)) * (∑ k ∈ K, peak w y k) ≤ tail w x
    rw [show 1 - (z - 1) = 2 - z by ring]
    simpa [tail] using hscaled

#print axioms high_of_cut_gt_one
#print axioms other_big_eq_cap
#print axioms two_big_slots

end GraphBalancing
