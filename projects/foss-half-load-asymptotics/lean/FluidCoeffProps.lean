import FluidPath
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace FossHalfLoad

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators Pointwise

noncomputable section

section FluidScaling

private lemma fillWork_nonneg (w : List ℝ) (y : ℝ) : 0 ≤ fillWork w y := by
  unfold fillWork
  exact List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact le_max_left _ _

private lemma fillWork_mono (w : List ℝ) : Monotone (fillWork w) := by
  intro y₁ y₂ hy
  unfold fillWork
  induction w with
  | nil => simp
  | cons u ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : max 0 (y₁ - u) ≤ max 0 (y₂ - u) := max_le_max_left 0 (by linarith)
    linarith

private lemma fillWork_scale {c : ℝ} (hc : 0 < c) (w : List ℝ) (y : ℝ) :
    fillWork (w.map (c * ·)) (c * y) = c * fillWork w y := by
  unfold fillWork
  induction w with
  | nil => simp
  | cons u ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have h1 : max 0 (c * y - c * u) = c * max 0 (y - u) := by
      rw [← mul_sub, mul_max_of_nonneg _ _ hc.le, mul_zero]
    rw [h1]; ring

private lemma fillWork_bddBelow_set (ρ t : ℝ) (w : List ℝ) (hw : w ≠ []) (hρt : 0 < ρ * t) :
    BddBelow {y : ℝ | ρ * t ≤ fillWork w y} := by
  cases w with
  | nil => exact absurd rfl hw
  | cons u ws =>
    refine ⟨(u :: ws).foldr min u, ?_⟩
    intro y hy
    by_contra hlt
    push Not at hlt
    have hzero : fillWork (u :: ws) y = 0 := by
      unfold fillWork
      have hall : ∀ x ∈ (u :: ws), max 0 (y - x) = 0 := by
        intro x hx
        have hmin_le : (u :: ws).foldr min u ≤ x := by
          have hmem : ∀ (a : ℝ) (l : List ℝ) (z : ℝ), z ∈ l → l.foldr min a ≤ z := fun a l z hz => by
            induction l with
            | nil => cases hz
            | cons b bs ihb =>
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (ihb hz')
          exact hmem u (u :: ws) x hx
        exact max_eq_left (by linarith)
      rw [List.sum_eq_zero]
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      exact hall x hx
    have hy' : ρ * t ≤ fillWork (u :: ws) y := hy
    rw [hzero] at hy'
    linarith

private lemma fillWork_nonempty_set (ρ t : ℝ) (w : List ℝ) (hw : w ≠ []) :
    {y : ℝ | ρ * t ≤ fillWork w y}.Nonempty := by
  cases w with
  | nil => exact absurd rfl hw
  | cons u ws =>
    refine ⟨u + max 0 (ρ * t), ?_⟩
    simp only [Set.mem_setOf_eq, fillWork, List.map_cons, List.sum_cons]
    have hrest : 0 ≤ (ws.map (fun x => max 0 (u + max 0 (ρ * t) - x))).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left _ _
    have hhead : ρ * t ≤ max 0 (u + max 0 (ρ * t) - u) := by
      have : u + max 0 (ρ * t) - u = max 0 (ρ * t) := by ring
      rw [this]
      exact (le_max_right _ _).trans (le_max_right _ _)
    linarith

/-- Exact water-level equation `fillWork w (waterLevel ρ t w) = ρ * t` for `w ≠ []` and `ρ * t > 0`. -/
lemma fillWork_waterLevel_eq {ρ t : ℝ} {w : List ℝ} (hw : w ≠ []) (hρt : 0 < ρ * t) :
    fillWork w (waterLevel ρ t w) = ρ * t := by
  set S : Set ℝ := {y : ℝ | ρ * t ≤ fillWork w y}
  have hne : S.Nonempty := fillWork_nonempty_set ρ t w hw
  have hbdd : BddBelow S := fillWork_bddBelow_set ρ t w hw hρt
  have hclosed : IsClosed S := isClosed_le continuous_const (fillWork_continuous w)
  have hge : ρ * t ≤ fillWork w (sInf S) := hclosed.csInf_mem hne hbdd
  have hle : fillWork w (sInf S) ≤ ρ * t := by
    by_contra hgt
    push Not at hgt
    have hcont := (fillWork_continuous w).tendsto (sInf S)
    have hev : ∀ᶠ y in 𝓝 (sInf S), ρ * t < fillWork w y := hcont.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    have hmem : sInf S - ε / 2 ∈ S := by
      have hd : dist (sInf S - ε / 2) (sInf S) < ε := by
        rw [Real.dist_eq, show sInf S - ε / 2 - sInf S = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
      exact (hball hd).le
    have hle_inf : sInf S ≤ sInf S - ε / 2 := csInf_le hbdd hmem
    linarith
  exact le_antisymm hle hge

private lemma waterLevel_scale {c ρ t : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (ht : 0 < t)
    {w : List ℝ} (hw : w ≠ []) :
    waterLevel ρ (c * t) (w.map (c * ·)) = c * waterLevel ρ t w := by
  have h1 : {y : ℝ | ρ * (c * t) ≤ fillWork (w.map (c * ·)) y} =
      (c * ·) '' {z : ℝ | ρ * t ≤ fillWork w z} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hy
      refine ⟨y / c, ?_, mul_div_cancel₀ y hc.ne'⟩
      have hsc := fillWork_scale hc w (y / c)
      rw [mul_div_cancel₀ y hc.ne'] at hsc
      rw [hsc] at hy
      have : c * (ρ * t) ≤ c * fillWork w (y / c) := by linarith
      exact le_of_mul_le_mul_left this hc
    · rintro ⟨z, hz, rfl⟩
      rw [fillWork_scale hc w z]
      nlinarith
  unfold waterLevel
  rw [h1]
  have hne : {z : ℝ | ρ * t ≤ fillWork w z}.Nonempty := fillWork_nonempty_set ρ t w hw
  have hbdd : BddBelow {z : ℝ | ρ * t ≤ fillWork w z} := fillWork_bddBelow_set ρ t w hw (mul_pos hρ ht)
  exact le_antisymm
    (csInf_le ((monotone_mul_left_of_nonneg hc.le).map_bddBelow hbdd) ⟨sInf _,
      (isClosed_le continuous_const (fillWork_continuous w)).csInf_mem hne hbdd, rfl⟩)
    (le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hbdd hz) hc.le))

private lemma fluidAdvance_scale {c ρ t : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (ht : 0 < t)
    {w : List ℝ} (hw : w ≠ []) :
    fluidAdvance ρ (c * t) (w.map (c * ·)) = (fluidAdvance ρ t w).map (c * ·) := by
  unfold fluidAdvance
  rw [waterLevel_scale hc hρ ht hw, List.map_map, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  dsimp only [Function.comp_def]
  rw [← mul_max_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le, ← mul_sub]

private lemma orderedInsert_scale {c : ℝ} (hc : 0 < c) (x : ℝ) (w : List ℝ) :
    List.orderedInsert (· ≤ ·) (c * x) (w.map (c * ·)) =
      (List.orderedInsert (· ≤ ·) x w).map (c * ·) := by
  induction w with
  | nil => simp
  | cons u ws ih =>
    simp only [List.map_cons, List.orderedInsert]
    by_cases h : x ≤ u
    · have hc' : c * x ≤ c * u := mul_le_mul_of_nonneg_left h hc.le
      simp [h, hc']
    · have hc' : ¬ (c * x ≤ c * u) := fun hle => h (le_of_mul_le_mul_left hle hc)
      simp [h, hc', ih]

private lemma insertionSort_scale {c : ℝ} (hc : 0 < c) (w : List ℝ) :
    (w.map (c * ·)).insertionSort (· ≤ ·) = (w.insertionSort (· ≤ ·)).map (c * ·) := by
  induction w with
  | nil => simp
  | cons u ws ih =>
    simp only [List.map_cons, List.insertionSort_cons, ih]
    exact orderedInsert_scale hc u _

private lemma fluidInsert_scale {c : ℝ} (hc : 0 < c) (z : ℝ) (w : List ℝ) :
    fluidInsert (c * z) (w.map (c * ·)) = (fluidInsert z w).map (c * ·) := by
  cases w with
  | nil => rfl
  | cons u ws =>
    unfold fluidInsert
    simp only [List.map_cons]
    rw [← mul_add, ← List.map_cons, insertionSort_scale hc]

private lemma fluidInsert_length (z : ℝ) (w : List ℝ) :
    (fluidInsert z w).length = w.length := by
  cases w with
  | nil => rfl
  | cons u ws =>
    unfold fluidInsert
    exact (List.perm_insertionSort (· ≤ ·) ((u + z) :: ws)).length_eq

private lemma fluidAdvance_length (ρ t : ℝ) (w : List ℝ) :
    (fluidAdvance ρ t w).length = w.length := by
  unfold fluidAdvance; simp

private lemma fluidInsert_sorted (z : ℝ) (w : List ℝ) :
    (fluidInsert z w).Pairwise (· ≤ ·) := by
  cases w with
  | nil => simp [fluidInsert]
  | cons u ws =>
    unfold fluidInsert
    exact List.pairwise_insertionSort (· ≤ ·) _

private lemma fluidAdvance_sorted (ρ t : ℝ) {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) :
    (fluidAdvance ρ t w).Pairwise (· ≤ ·) := by
  unfold fluidAdvance
  refine hw.map _ fun a b hab => ?_
  have h1 : max a (waterLevel ρ t w) ≤ max b (waterLevel ρ t w) := max_le_max_right _ hab
  have h2 : max (max a (waterLevel ρ t w)) t ≤ max (max b (waterLevel ρ t w)) t := max_le_max_right _ h1
  linarith

private lemma fluidRun_scale {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∀ (jobs : List (ℝ × ℝ)) (w : List ℝ), w ≠ [] →
      (∀ p ∈ jobs, 0 < p.1) → (jobs.map Prod.fst).Pairwise (· > ·) →
      fluidRun ρ (jobs.map (fun p => (c * p.1, c * p.2))) (w.map (c * ·)) =
        (fluidRun ρ jobs w).map (c * ·) := by
  intro jobs
  induction jobs with
  | nil => intro w _ _ _; simp [fluidRun]
  | cons p rest ih =>
    intro w hw hpos hanti
    rcases p with ⟨a, z⟩
    simp only [List.map_cons, fluidRun]
    have hnext_eq : ((rest.map (fun q => (c * q.1, c * q.2))).headD (0, 0)).1 = c * (rest.headD (0, 0)).1 := by
      cases rest with
      | nil => simp
      | cons q qs => simp
    rw [hnext_eq, ← mul_sub]
    have hdt_pos : 0 < a - (rest.headD (0, 0)).1 := by
      cases rest with
      | nil =>
        have ha : 0 < a := hpos (a, z) (by simp)
        simpa using ha
      | cons q qs =>
        simp only [List.map_cons, List.pairwise_cons] at hanti
        have hgt : a > q.1 := hanti.1 q.1 (by simp)
        simpa using sub_pos.mpr hgt
    have hins_ne : fluidInsert z w ≠ [] := by
      intro hnil
      have := fluidInsert_length z w
      rw [hnil] at this
      exact hw (List.length_eq_zero_iff.mp this.symm)
    rw [fluidInsert_scale hc z w, fluidAdvance_scale hc hρ hdt_pos hins_ne]
    have hadv_ne : fluidAdvance ρ (a - (rest.headD (0, 0)).1) (fluidInsert z w) ≠ [] := by
      intro hnil
      have := fluidAdvance_length ρ (a - (rest.headD (0, 0)).1) (fluidInsert z w)
      rw [hnil] at this
      exact hins_ne (List.length_eq_zero_iff.mp this.symm)
    have hpos' : ∀ q ∈ rest, 0 < q.1 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hanti' : (rest.map Prod.fst).Pairwise (· > ·) := (List.pairwise_cons.mp hanti).2
    exact ih _ hadv_ne hpos' hanti'

/-- Degree-1 ray homogeneity of `fluidDelay s ρ` on admissible mark vectors. -/
theorem fluidDelay_scale {s j : ℕ} (hs : 1 ≤ s) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    {v : MarkVector j} (hv : admissibleMarks v) :
    fluidDelay s ρ (fun i => (c * (v i).1, c * (v i).2)) = c * fluidDelay s ρ v := by
  unfold fluidDelay
  have hrep_ne : List.replicate s (0 : ℝ) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hrep_map : List.replicate s (0 : ℝ) = (List.replicate s (0 : ℝ)).map (c * ·) := by
    simp
  have hofFn_map : List.ofFn (fun i : Fin j => (c * (v i).1, c * (v i).2)) =
      (List.ofFn v).map (fun p => (c * p.1, c * p.2)) := by
    rw [List.map_ofFn]; rfl
  have hpos : ∀ p ∈ List.ofFn v, 0 < p.1 := by
    intro p hp; rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact (hv.2 i).1
  have hanti : ((List.ofFn v).map Prod.fst).Pairwise (· > ·) := by
    rw [List.map_ofFn, List.pairwise_ofFn]
    intro i₁ i₂ hlt
    exact hv.1 hlt
  rw [hofFn_map]
  conv_lhs => rw [hrep_map]
  rw [fluidRun_scale hc hρ (List.ofFn v) (List.replicate s 0) hrep_ne hpos hanti]
  cases hrun : fluidRun ρ (List.ofFn v) (List.replicate s 0) with
  | nil => simp
  | cons hd tl => simp

end FluidScaling

section FluidContinuity

private lemma fillWork_abs_diff_lists {w₁ w₂ : List ℝ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (h : List.Forall₂ (fun a b => |a - b| ≤ δ) w₁ w₂) (y : ℝ) :
    |fillWork w₁ y - fillWork w₂ y| ≤ (w₁.length : ℝ) * δ := by
  induction h with
  | nil => simp [fillWork]
  | cons hab _ ih =>
    rename_i a b l₁ l₂ hrest
    simp only [fillWork, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : |max 0 (y - a) - max 0 (y - b)| ≤ δ := by
      have hmax : |max 0 (y - a) - max 0 (y - b)| ≤ |(y - a) - (y - b)| := by
        have h := abs_max_sub_max_le_max 0 (y - a) 0 (y - b)
        simpa using h
      have hsub : |(y - a) - (y - b)| = |a - b| := by
        rw [show (y - a) - (y - b) = -(a - b) by ring, abs_neg]
      linarith
    have htri : |(max 0 (y - a) + (l₁.map (fun u => max 0 (y - u))).sum) -
        (max 0 (y - b) + (l₂.map (fun u => max 0 (y - u))).sum)| ≤
        |max 0 (y - a) - max 0 (y - b)| + |fillWork l₁ y - fillWork l₂ y| := by
      rw [show (max 0 (y - a) + (l₁.map (fun u => max 0 (y - u))).sum) -
          (max 0 (y - b) + (l₂.map (fun u => max 0 (y - u))).sum) =
          (max 0 (y - a) - max 0 (y - b)) + (fillWork l₁ y - fillWork l₂ y) by unfold fillWork; ring]
      exact abs_add_le _ _
    linarith

private lemma fillWork_add_ge_of_pos {w : List ℝ} {y h : ℝ} (hy : 0 < fillWork w y) (hh : 0 ≤ h) :
    fillWork w y + h ≤ fillWork w (y + h) := by
  induction w with
  | nil => simp [fillWork] at hy
  | cons u ws ih =>
    simp only [fillWork, List.map_cons, List.sum_cons] at hy ⊢
    by_cases hu : 0 < y - u
    · have h1 : max 0 (y - u) + h ≤ max 0 (y + h - u) := by
        rw [max_eq_right hu.le, max_eq_right (by linarith)]; linarith
      have h2 : fillWork ws y ≤ fillWork ws (y + h) := fillWork_mono ws (by linarith)
      unfold fillWork at h2; linarith
    · have h0 : max 0 (y - u) = 0 := max_eq_left (not_lt.mp hu)
      have hws : 0 < fillWork ws y := by unfold fillWork; linarith
      have hih := ih hws
      have hu_nn : 0 ≤ max 0 (y + h - u) := le_max_left _ _
      unfold fillWork at hih; linarith

private lemma waterLevel_abs_diff {ρ t₁ t₂ δ : ℝ} (hρ : 0 < ρ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hδ : 0 ≤ δ) {w₁ w₂ : List ℝ} (hw₁ : w₁ ≠ [])
    (h : List.Forall₂ (fun a b => |a - b| ≤ δ) w₁ w₂) :
    |waterLevel ρ t₁ w₁ - waterLevel ρ t₂ w₂| ≤ ρ * |t₁ - t₂| + (w₁.length : ℝ) * δ := by
  have hlen : w₁.length = w₂.length := h.length_eq
  have hw₂ : w₂ ≠ [] := fun hnil => hw₁ (List.length_eq_zero_iff.mp (by rw [hlen, hnil]; rfl))
  set E : ℝ := ρ * |t₁ - t₂| + (w₁.length : ℝ) * δ
  have hE_nn : 0 ≤ E := add_nonneg (mul_nonneg hρ.le (abs_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hδ)
  have hside : ∀ (a b : List ℝ) (ta tb : ℝ), a ≠ [] → b ≠ [] → 0 < ta → 0 < tb →
      List.Forall₂ (fun u v => |u - v| ≤ δ) a b →
      waterLevel ρ tb b ≤ waterLevel ρ ta a + (ρ * |ta - tb| + (a.length : ℝ) * δ) := by
    intro a b ta tb ha hb hta htb hab
    set E' : ℝ := ρ * |ta - tb| + (a.length : ℝ) * δ
    have hE'_nn : 0 ≤ E' := add_nonneg (mul_nonneg hρ.le (abs_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hδ)
    have hya : fillWork a (waterLevel ρ ta a) = ρ * ta := fillWork_waterLevel_eq ha (mul_pos hρ hta)
    have hstep1 : ρ * ta + E' ≤ fillWork a (waterLevel ρ ta a + E') := by
      have := fillWork_add_ge_of_pos (w := a) (y := waterLevel ρ ta a) (h := E')
        (by rw [hya]; exact mul_pos hρ hta) hE'_nn
      linarith
    have hdiff := (abs_le.mp (fillWork_abs_diff_lists hδ hab (waterLevel ρ ta a + E'))).2
    have hstep2 : ρ * tb ≤ fillWork b (waterLevel ρ ta a + E') := by
      have htab : tb - ta ≤ |ta - tb| := by
        rw [abs_sub_comm]; exact le_abs_self _
      nlinarith
    exact csInf_le (fillWork_bddBelow_set ρ tb b hb (mul_pos hρ htb)) hstep2
  rw [abs_le]
  have hsym : List.Forall₂ (fun u v => |u - v| ≤ δ) w₂ w₁ :=
    h.flip.imp fun {a b} hab => by rwa [abs_sub_comm]
  constructor
  · have := hside w₁ w₂ t₁ t₂ hw₁ hw₂ ht₁ ht₂ h
    linarith
  · have := hside w₂ w₁ t₂ t₁ hw₂ hw₁ ht₂ ht₁ hsym
    rw [← hlen, abs_sub_comm] at this
    linarith

private lemma fluidAdvance_abs_diff {ρ t₁ t₂ δ : ℝ} (hρ : 0 < ρ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hδ : 0 ≤ δ) {w₁ w₂ : List ℝ} (hw₁ : w₁ ≠ [])
    (h : List.Forall₂ (fun a b => |a - b| ≤ δ) w₁ w₂) :
    List.Forall₂ (fun a b => |a - b| ≤ (1 + (w₁.length : ℝ)) * δ + (ρ + 2) * |t₁ - t₂|)
      (fluidAdvance ρ t₁ w₁) (fluidAdvance ρ t₂ w₂) := by
  have hy := waterLevel_abs_diff hρ ht₁ ht₂ hδ hw₁ h
  unfold fluidAdvance
  rw [List.forall₂_map_right_iff, List.forall₂_map_left_iff]
  refine h.imp fun {u₁ u₂} hu => ?_
  have h1 : |max u₁ (waterLevel ρ t₁ w₁) - max u₂ (waterLevel ρ t₂ w₂)| ≤
      max |u₁ - u₂| |waterLevel ρ t₁ w₁ - waterLevel ρ t₂ w₂| := abs_max_sub_max_le_max _ _ _ _
  have h2 : |max (max u₁ (waterLevel ρ t₁ w₁)) t₁ - max (max u₂ (waterLevel ρ t₂ w₂)) t₂| ≤
      max |max u₁ (waterLevel ρ t₁ w₁) - max u₂ (waterLevel ρ t₂ w₂)| |t₁ - t₂| :=
    abs_max_sub_max_le_max _ _ _ _
  have h3 : |(max (max u₁ (waterLevel ρ t₁ w₁)) t₁ - t₁) - (max (max u₂ (waterLevel ρ t₂ w₂)) t₂ - t₂)| ≤
      |max (max u₁ (waterLevel ρ t₁ w₁)) t₁ - max (max u₂ (waterLevel ρ t₂ w₂)) t₂| + |t₁ - t₂| := by
    rw [show (max (max u₁ (waterLevel ρ t₁ w₁)) t₁ - t₁) - (max (max u₂ (waterLevel ρ t₂ w₂)) t₂ - t₂) =
        (max (max u₁ (waterLevel ρ t₁ w₁)) t₁ - max (max u₂ (waterLevel ρ t₂ w₂)) t₂) - (t₁ - t₂) by ring]
    exact abs_sub _ _
  have hmax_bound : max |u₁ - u₂| |waterLevel ρ t₁ w₁ - waterLevel ρ t₂ w₂| ≤
      (1 + (w₁.length : ℝ)) * δ + ρ * |t₁ - t₂| := by
    refine max_le ?_ ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) w₁.length, abs_nonneg (t₁ - t₂)]
    · linarith
  have hmax_bound2 : max |max u₁ (waterLevel ρ t₁ w₁) - max u₂ (waterLevel ρ t₂ w₂)| |t₁ - t₂| ≤
      (1 + (w₁.length : ℝ)) * δ + (ρ + 1) * |t₁ - t₂| := by
    refine max_le (h1.trans (by nlinarith [abs_nonneg (t₁ - t₂)])) ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) w₁.length, abs_nonneg (t₁ - t₂)]
  linarith

private lemma orderedInsert_eq_cons_of_le {x : ℝ} {xs : List ℝ} (h : ∀ u ∈ xs, x ≤ u) :
    List.orderedInsert (· ≤ ·) x xs = x :: xs := by
  cases xs with
  | nil => rfl
  | cons a tl =>
    simp only [List.orderedInsert, if_pos (h a (by simp))]

private lemma insertionSort_eq_self_of_pairwise {xs : List ℝ} (h : xs.Pairwise (· ≤ ·)) :
    xs.insertionSort (· ≤ ·) = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    rw [List.pairwise_cons] at h
    rw [List.insertionSort_cons, ih h.2]
    exact orderedInsert_eq_cons_of_le h.1

private lemma orderedInsert_forall₂_abs_diff {ε : ℝ} :
    ∀ {xs ys : List ℝ}, xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      List.Forall₂ (fun a b => |a - b| ≤ ε) xs ys →
      ∀ {x y : ℝ}, |x - y| ≤ ε →
        List.Forall₂ (fun a b => |a - b| ≤ ε)
          (List.orderedInsert (· ≤ ·) x xs) (List.orderedInsert (· ≤ ·) y ys) := by
  intro xs ys hxs hys hxy
  induction hxy with
  | nil =>
    intro x y h
    exact List.Forall₂.cons h List.Forall₂.nil
  | cons hab hrest ih =>
    rename_i a b l₁ l₂
    intro x y hxy_le
    rw [List.pairwise_cons] at hxs hys
    simp only [List.orderedInsert]
    by_cases hxa : x ≤ a
    · by_cases hyb : y ≤ b
      · simp only [hxa, hyb, ↓reduceIte]
        exact List.Forall₂.cons hxy_le (List.Forall₂.cons hab hrest)
      · simp only [hxa, hyb, ↓reduceIte]
        have hby : b < y := not_le.mp hyb
        have hxb : |x - b| ≤ ε := by
          rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        have hay : |a - y| ≤ ε := by
          rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        refine List.Forall₂.cons hxb ?_
        rw [← orderedInsert_eq_cons_of_le hxs.1]
        exact ih hxs.2 hys.2 hay
    · by_cases hyb : y ≤ b
      · simp only [hxa, hyb, ↓reduceIte]
        have hax : a < x := not_le.mp hxa
        have hay : |a - y| ≤ ε := by
          rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        have hxb : |x - b| ≤ ε := by
          rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        refine List.Forall₂.cons hay ?_
        rw [← orderedInsert_eq_cons_of_le hys.1]
        exact ih hxs.2 hys.2 hxb
      · simp only [hxa, hyb, ↓reduceIte]
        exact List.Forall₂.cons hab (ih hxs.2 hys.2 hxy_le)

private lemma fluidInsert_abs_diff {δ δz : ℝ} (_hδ : 0 ≤ δ) (_hδz : 0 ≤ δz)
    {w₁ w₂ : List ℝ} (hw₁ : w₁.Pairwise (· ≤ ·)) (hw₂ : w₂.Pairwise (· ≤ ·))
    (h : List.Forall₂ (fun a b => |a - b| ≤ δ) w₁ w₂) {z₁ z₂ : ℝ} (hz : |z₁ - z₂| ≤ δz) :
    List.Forall₂ (fun a b => |a - b| ≤ δ + δz) (fluidInsert z₁ w₁) (fluidInsert z₂ w₂) := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons hab hrest =>
    rename_i a b l₁ l₂
    rw [List.pairwise_cons] at hw₁ hw₂
    dsimp only [fluidInsert]
    rw [List.insertionSort_cons, List.insertionSort_cons,
      insertionSort_eq_self_of_pairwise hw₁.2, insertionSort_eq_self_of_pairwise hw₂.2]
    have hhead : |(a + z₁) - (b + z₂)| ≤ δ + δz := by
      rw [show (a + z₁) - (b + z₂) = (a - b) + (z₁ - z₂) by ring]
      exact (abs_add_le _ _).trans (add_le_add hab hz)
    have hrest' : List.Forall₂ (fun u v => |u - v| ≤ δ + δz) l₁ l₂ :=
      hrest.imp fun {u v} hu => by linarith
    exact orderedInsert_forall₂_abs_diff hw₁.2 hw₂.2 hrest' hhead

/-- Quantitative Lipschitz-like perturbation bound for `fluidRun ρ` on positive-gap job lists. -/
private lemma fluidRun_abs_diff {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (jobs₁ jobs₂ : List (ℝ × ℝ)) (w₁ w₂ : List ℝ) (δ ε : ℝ),
      0 ≤ δ → 0 ≤ ε → w₁ ≠ [] →
      w₁.Pairwise (· ≤ ·) → w₂.Pairwise (· ≤ ·) →
      List.Forall₂ (fun a b => |a - b| ≤ δ) w₁ w₂ →
      List.Forall₂ (fun p q => |p.1 - q.1| ≤ ε ∧ |p.2 - q.2| ≤ ε) jobs₁ jobs₂ →
      (∀ p ∈ jobs₁, 0 < p.1) → (jobs₁.map Prod.fst).Pairwise (· > ·) →
      (∀ p ∈ jobs₂, 0 < p.1) → (jobs₂.map Prod.fst).Pairwise (· > ·) →
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ w₁' w₂' jobs₁' jobs₂' δ' ε',
          0 ≤ δ' → 0 ≤ ε' → w₁'.length = w₁.length → jobs₁'.length = jobs₁.length →
          w₁'.Pairwise (· ≤ ·) → w₂'.Pairwise (· ≤ ·) →
          List.Forall₂ (fun a b => |a - b| ≤ δ') w₁' w₂' →
          List.Forall₂ (fun p q => |p.1 - q.1| ≤ ε' ∧ |p.2 - q.2| ≤ ε') jobs₁' jobs₂' →
          (∀ p ∈ jobs₁', 0 < p.1) → (jobs₁'.map Prod.fst).Pairwise (· > ·) →
          (∀ p ∈ jobs₂', 0 < p.1) → (jobs₂'.map Prod.fst).Pairwise (· > ·) →
          List.Forall₂ (fun a b => |a - b| ≤ C₁ * δ' + C₂ * ε')
            (fluidRun ρ jobs₁' w₁') (fluidRun ρ jobs₂' w₂')) := by
  intro jobs₁ _ w₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Prove uniform Lipschitz constants C₁, C₂ depending only on s = w₁.length and k = jobs₁.length
  suffices hgen : ∀ (k s : ℕ), 1 ≤ s →
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        ∀ (jobs₁' jobs₂' : List (ℝ × ℝ)) (w₁' w₂' : List ℝ) (δ' ε' : ℝ),
          0 ≤ δ' → 0 ≤ ε' → w₁'.length = s → jobs₁'.length = k →
          w₁'.Pairwise (· ≤ ·) → w₂'.Pairwise (· ≤ ·) →
          List.Forall₂ (fun a b => |a - b| ≤ δ') w₁' w₂' →
          List.Forall₂ (fun p q => |p.1 - q.1| ≤ ε' ∧ |p.2 - q.2| ≤ ε') jobs₁' jobs₂' →
          (∀ p ∈ jobs₁', 0 < p.1) → (jobs₁'.map Prod.fst).Pairwise (· > ·) →
          (∀ p ∈ jobs₂', 0 < p.1) → (jobs₂'.map Prod.fst).Pairwise (· > ·) →
          List.Forall₂ (fun a b => |a - b| ≤ C₁ * δ' + C₂ * ε')
            (fluidRun ρ jobs₁' w₁') (fluidRun ρ jobs₂' w₂') by
    have hs : 1 ≤ w₁.length := List.length_pos_iff.mpr (by assumption)
    obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := hgen jobs₁.length w₁.length hs
    exact ⟨C₁, C₂, hC₁, hC₂, fun w₁' w₂' j₁' j₂' δ' ε' hδ' hε' hwl hjl =>
      hbound j₁' j₂' w₁' w₂' δ' ε' hδ' hε' hwl hjl⟩
  intro k
  induction k with
  | zero =>
    intro s _
    refine ⟨1, 0, by norm_num, le_rfl, ?_⟩
    intro j₁ j₂ w₁ w₂ δ' ε' _ _ _ hj₁ _ _ hw hj _ _ _ _
    cases j₁ with
    | nil =>
      cases hj
      simpa [fluidRun] using hw
    | cons _ _ => simp at hj₁
  | succ k ih =>
    intro s hs
    obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := ih s hs
    refine ⟨C₁ * (1 + (s : ℝ)), C₁ * ((1 + (s : ℝ)) + 2 * (ρ + 2)) + C₂, by positivity, by positivity, ?_⟩
    intro j₁ j₂ w₁ w₂ δ' ε' hδ' hε' hwl hj₁ hw₁s hw₂s hw hj hp₁ ha₁ hp₂ ha₂
    cases hj with
    | nil => simp at hj₁
    | cons hhead htail =>
      rename_i p₁ p₂ r₁ r₂
      rcases p₁ with ⟨a₁, z₁⟩
      rcases p₂ with ⟨a₂, z₂⟩
      simp only [fluidRun]
      have hw₁_ne : w₁ ≠ [] := fun hnil => by rw [hnil] at hwl; simp at hwl; omega
      have hins := fluidInsert_abs_diff hδ' hε' hw₁s hw₂s hw hhead.2
      have hins_len : (fluidInsert z₁ w₁).length = s := by rw [fluidInsert_length, hwl]
      have hins_ne : fluidInsert z₁ w₁ ≠ [] := fun hnil => by rw [hnil] at hins_len; simp at hins_len; omega
      have hdt₁ : 0 < a₁ - (r₁.headD (0, 0)).1 := by
        cases r₁ with
        | nil => simpa using hp₁ (a₁, z₁) (by simp)
        | cons q _ =>
          simp only [List.map_cons, List.pairwise_cons] at ha₁
          simpa using sub_pos.mpr (ha₁.1 q.1 (by simp))
      have hdt₂ : 0 < a₂ - (r₂.headD (0, 0)).1 := by
        cases r₂ with
        | nil => simpa using hp₂ (a₂, z₂) (by simp)
        | cons q _ =>
          simp only [List.map_cons, List.pairwise_cons] at ha₂
          simpa using sub_pos.mpr (ha₂.1 q.1 (by simp))
      have hdt_diff : |(a₁ - (r₁.headD (0, 0)).1) - (a₂ - (r₂.headD (0, 0)).1)| ≤ 2 * ε' := by
        rcases htail with _ | @⟨q₁, q₂, _, _, hq, _⟩
        · simp only [List.headD_nil, sub_zero]
          linarith [hhead.1]
        · simp only [List.headD_cons]
          rw [show (a₁ - q₁.1) - (a₂ - q₂.1) = (a₁ - a₂) - (q₁.1 - q₂.1) by ring]
          exact (abs_sub _ _).trans (by linarith [hhead.1, hq.1])
      have hadv := fluidAdvance_abs_diff hρ hdt₁ hdt₂ (add_nonneg hδ' hε') hins_ne hins
      have hadv' : List.Forall₂ (fun a b => |a - b| ≤ (1 + (s : ℝ)) * (δ' + ε') + (ρ + 2) * (2 * ε'))
          (fluidAdvance ρ (a₁ - (r₁.headD (0, 0)).1) (fluidInsert z₁ w₁))
          (fluidAdvance ρ (a₂ - (r₂.headD (0, 0)).1) (fluidInsert z₂ w₂)) :=
        hadv.imp fun {u v} hle => by
          rw [hins_len] at hle
          nlinarith
      have hstep := hbound r₁ r₂ _ _ ((1 + (s : ℝ)) * (δ' + ε') + (ρ + 2) * (2 * ε')) ε'
        (by positivity) hε' (by rw [fluidAdvance_length, hins_len]) (by simp at hj₁; omega)
        (fluidAdvance_sorted ρ _ (fluidInsert_sorted _ _))
        (fluidAdvance_sorted ρ _ (fluidInsert_sorted _ _))
        hadv' htail
        (fun q hq => hp₁ q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.mp ha₁).2
        (fun q hq => hp₂ q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.mp ha₂).2
      refine hstep.imp fun {u v} hle => ?_
      linarith

/-- `{v : MarkVector j | admissibleMarks v}` is open in `MarkVector j`. -/
theorem isOpen_admissibleMarks (j : ℕ) : IsOpen {v : MarkVector j | admissibleMarks v} := by
  have heq : {v : MarkVector j | admissibleMarks v} =
      (⋂ i₁ : Fin j, ⋂ i₂ : Fin j, ⋂ (_ : i₁ < i₂), {v : MarkVector j | (v i₂).1 < (v i₁).1}) ∩
      (⋂ i : Fin j, {v : MarkVector j | 0 < (v i).1} ∩ {v : MarkVector j | 0 < (v i).2}) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, admissibleMarks, StrictAnti]
  rw [heq]
  refine (isOpen_iInter_of_finite fun i₁ => isOpen_iInter_of_finite fun i₂ =>
    isOpen_iInter_of_finite fun _ => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
  · exact isOpen_lt (continuous_fst.comp (continuous_apply i₂)) (continuous_fst.comp (continuous_apply i₁))
  · exact (isOpen_lt continuous_const (continuous_fst.comp (continuous_apply i))).inter
      (isOpen_lt continuous_const (continuous_snd.comp (continuous_apply i)))

/-- `fluidDelay s ρ` is continuous on the open set of admissible mark vectors. -/
theorem continuousOn_fluidDelay {s j : ℕ} (hs : 1 ≤ s) {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (fluidDelay s ρ : MarkVector j → ℝ) {v | admissibleMarks v} := by
  intro v hv
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hrep_ne : List.replicate s (0 : ℝ) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hrep_sorted : (List.replicate s (0 : ℝ)).Pairwise (· ≤ ·) :=
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hpos : ∀ p ∈ List.ofFn v, 0 < p.1 := fun p hp => by
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact (hv.2 i).1
  have hanti : ((List.ofFn v).map Prod.fst).Pairwise (· > ·) := by
    rw [List.map_ofFn, List.pairwise_ofFn]; intro i₁ i₂ hlt; exact hv.1 hlt
  obtain ⟨C₁, C₂, _, hC₂, hbound⟩ := fluidRun_abs_diff hρ (List.ofFn v) (List.ofFn v)
    (List.replicate s 0) (List.replicate s 0) 0 0 le_rfl le_rfl hrep_ne hrep_sorted hrep_sorted
    (List.forall₂_same.mpr fun _ _ => by simp)
    (List.forall₂_same.mpr fun _ _ => by simp) hpos hanti hpos hanti
  refine ⟨η / (C₂ + 1), by positivity, fun w hw hdist => ?_⟩
  have hε : 0 < η / (C₂ + 1) := by positivity
  have hpos_w : ∀ p ∈ List.ofFn w, 0 < p.1 := fun p hp => by
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact (hw.2 i).1
  have hanti_w : ((List.ofFn w).map Prod.fst).Pairwise (· > ·) := by
    rw [List.map_ofFn, List.pairwise_ofFn]; intro i₁ i₂ hlt; exact hw.1 hlt
  have hjobs : List.Forall₂ (fun p q => |p.1 - q.1| ≤ η / (C₂ + 1) ∧ |p.2 - q.2| ≤ η / (C₂ + 1))
      (List.ofFn w) (List.ofFn v) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i hi₁ hi₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hcoord : dist (w ⟨i, by simpa using hi₁⟩) (v ⟨i, by simpa using hi₂⟩) < η / (C₂ + 1) :=
      (dist_le_pi_dist w v ⟨i, by simpa using hi₁⟩).trans_lt hdist
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hcoord
    exact ⟨hcoord.1.le, hcoord.2.le⟩
  have hrun := hbound (List.replicate s 0) (List.replicate s 0) (List.ofFn w) (List.ofFn v)
    0 (η / (C₂ + 1)) le_rfl hε.le rfl (by simp) hrep_sorted hrep_sorted
    (List.forall₂_same.mpr fun _ _ => by simp) hjobs hpos_w hanti_w hpos hanti
  rw [Real.dist_eq]
  unfold fluidDelay
  have hhd_le : ∀ {l₁ l₂ : List ℝ} {B : ℝ}, 0 ≤ B →
      List.Forall₂ (fun a b => |a - b| ≤ B) l₁ l₂ → |l₁.headD 0 - l₂.headD 0| ≤ B := by
    intro l₁ l₂ B hB h
    cases h with
    | nil => simpa using hB
    | cons hhd _ => exact hhd
  have hlt : C₁ * 0 + C₂ * (η / (C₂ + 1)) < η := by
    have hfrac : C₂ / (C₂ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have : C₂ * (η / (C₂ + 1)) = (C₂ / (C₂ + 1)) * η := by ring
    nlinarith
  exact (hhd_le (by positivity) hrun).trans_lt hlt

/-- `{v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v}` is open. -/
theorem isOpen_admissible_fluidDelay_gt_one {s j : ℕ} (hs : 1 ≤ s) {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpen {v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v} := by
  have hopen_adm := isOpen_admissibleMarks j
  have hcont := continuousOn_fluidDelay (j := j) hs hρ
  have hpre := hcont.isOpen_inter_preimage hopen_adm (isOpen_Ioi (a := (1 : ℝ)))
  simpa [Set.inter_def, Set.mem_preimage, Set.mem_Ioi] using hpre

/-- The boundary `{v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v = 1}` is measurable
    and has Lebesgue measure zero (by degree-1 ray homogeneity and Tonelli). -/
theorem volume_fluidDelay_eq_one_zero {s j : ℕ} (hs : 1 ≤ s) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure (MarkVector j)) {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v = 1} = 0 := by
  set S : Set (MarkVector j) := {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v = 1}
  have hopen_adm := isOpen_admissibleMarks j
  have hcont := continuousOn_fluidDelay (j := j) hs hρ
  have hS_meas : MeasurableSet S := by
    have hgt := isOpen_admissible_fluidDelay_gt_one (j := j) hs hρ
    have hlt : IsOpen {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v < 1} := by
      have hpre := hcont.isOpen_inter_preimage hopen_adm (isOpen_Iio (a := (1 : ℝ)))
      simpa [Set.inter_def, Set.mem_preimage, Set.mem_Iio] using hpre
    have heq : S = {v : MarkVector j | admissibleMarks v} \
        ({v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v} ∪
         {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v < 1}) := by
      ext v
      simp only [S, Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨ha, he⟩
        exact ⟨ha, by rintro (⟨_, h1⟩ | ⟨_, h2⟩) <;> linarith⟩
      · rintro ⟨ha, hne⟩
        refine ⟨ha, ?_⟩
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with h1 | h2
        · exact hne (Or.inr ⟨ha, h1⟩)
        · exact hne (Or.inl ⟨ha, h2⟩)
    rw [heq]
    exact hopen_adm.measurableSet.diff (hgt.union hlt).measurableSet
  -- Define product set E = {(c, v) | c ∈ (1, 2) ∧ c⁻¹ • v ∈ S}
  let E : Set (ℝ × MarkVector j) := {p | p.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ (p.1⁻¹ : ℝ) • p.2 ∈ S}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {p : ℝ × MarkVector j | p.1 ∈ Set.Ioo (1 : ℝ) 2} :=
      measurableSet_Ioo.preimage measurable_fst
    have hsmul : Measurable (fun p : ℝ × MarkVector j => (p.1⁻¹ : ℝ) • p.2) :=
      (measurable_fst.inv).smul measurable_snd
    exact h1.inter (hS_meas.preimage hsmul)
  -- Lower bound via addHaar_smul: volume S ≤ ∫⁻ c in Ioo 1 2, ∫⁻ v, E.indicator 1 (c, v)
  have hlower : (volume : Measure (MarkVector j)) S ≤
      ∫⁻ c : ℝ, ∫⁻ v : MarkVector j, E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v)
        ∂(volume : Measure (MarkVector j)) ∂(volume : Measure ℝ) := by
    have hsec : ∀ c : ℝ, c ∈ Set.Ioo (1 : ℝ) 2 →
        (volume : Measure (MarkVector j)) S ≤
          ∫⁻ v : MarkVector j, E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v)
            ∂(volume : Measure (MarkVector j)) := by
      intro c hc
      have hc_pos : 0 < c := by linarith [hc.1]
      have hmeas_pre : MeasurableSet ((fun v : MarkVector j => (c⁻¹ : ℝ) • v) ⁻¹' S) :=
        hS_meas.preimage (measurable_const_smul c⁻¹)
      have hind_eq : (fun v : MarkVector j => E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v)) =
          ((fun v : MarkVector j => (c⁻¹ : ℝ) • v) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext v
        by_cases hv : (c⁻¹ : ℝ) • v ∈ S
        · have hmem : (c, v) ∈ E := ⟨hc, hv⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_preimage.mpr hv)]
        · have hnmem : (c, v) ∉ E := fun h => hv h.2
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem (mt Set.mem_preimage.mp hv)]
      rw [hind_eq, lintegral_indicator hmeas_pre, lintegral_one, Measure.restrict_apply_univ]
      -- Compute volume ((c⁻¹ • ·) ⁻¹' S) = (ENNReal.ofReal c * ENNReal.ofReal c)^j * volume S
      have hmap_real : (volume : Measure ℝ).map (fun x : ℝ => c⁻¹ * x) = ENNReal.ofReal c • volume := by
        rw [Real.map_volume_mul_left (inv_ne_zero hc_pos.ne'), inv_inv, abs_of_pos hc_pos]
      haveI : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℝ)) :=
        ⟨⟨⟨spanningSets (volume : Measure ℝ), fun _ => trivial,
          fun n => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top _ n),
          iUnion_spanningSets _⟩⟩⟩
      haveI : SigmaFinite ((ENNReal.ofReal c * ENNReal.ofReal c) • (volume : Measure (ℝ × ℝ))) :=
        ⟨⟨⟨spanningSets (volume : Measure (ℝ × ℝ)), fun _ => trivial,
          fun n => ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            (measure_spanningSets_lt_top _ n),
          iUnion_spanningSets _⟩⟩⟩
      have hmap_pair : (volume : Measure (ℝ × ℝ)).map (Prod.map (fun x : ℝ => c⁻¹ * x) (fun x : ℝ => c⁻¹ * x)) =
          (ENNReal.ofReal c * ENNReal.ofReal c) • (volume : Measure (ℝ × ℝ)) := by
        change (volume.prod volume).map _ = _
        rw [← Measure.map_prod_map _ _ (measurable_const_mul c⁻¹) (measurable_const_mul c⁻¹), hmap_real]
        refine Measure.prod_eq fun s t _ _ => ?_
        rw [Measure.smul_apply, smul_eq_mul]
        change ENNReal.ofReal c * ENNReal.ofReal c * (volume.prod volume) (s ×ˢ t) = _
        rw [Measure.prod_prod, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      have hmap_pi : (volume : Measure (MarkVector j)).map (fun v : MarkVector j => (c⁻¹ : ℝ) • v) =
          ((ENNReal.ofReal c * ENNReal.ofReal c) ^ j) • (volume : Measure (MarkVector j)) := by
        have hfn : (fun v : MarkVector j => (c⁻¹ : ℝ) • v) =
            fun v i => Prod.map (fun x : ℝ => c⁻¹ * x) (fun x : ℝ => c⁻¹ * x) (v i) := rfl
        rw [hfn]
        haveI : SigmaFinite ((volume : Measure (ℝ × ℝ)).map (Prod.map (fun x : ℝ => c⁻¹ * x) (fun x : ℝ => c⁻¹ * x))) := by
          rw [hmap_pair]; infer_instance
        change (Measure.pi fun _ : Fin j => (volume : Measure (ℝ × ℝ))).map _ = _
        rw [Measure.pi_map_pi (fun _ => ((measurable_const_mul c⁻¹).prodMap (measurable_const_mul c⁻¹)).aemeasurable)]
        simp_rw [hmap_pair]
        refine Measure.pi_eq fun s _ => ?_
        rw [Measure.smul_apply, smul_eq_mul]
        change (ENNReal.ofReal c * ENNReal.ofReal c) ^ j *
          (Measure.pi fun _ : Fin j => (volume : Measure (ℝ × ℝ))) (Set.univ.pi s) = _
        rw [Measure.pi_pi]
        simp_rw [Measure.smul_apply, smul_eq_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpre_eq : (volume : Measure (MarkVector j)) ((fun v : MarkVector j => (c⁻¹ : ℝ) • v) ⁻¹' S) =
          ((ENNReal.ofReal c * ENNReal.ofReal c) ^ j) * (volume : Measure (MarkVector j)) S := by
        rw [← Measure.map_apply (measurable_const_smul c⁻¹) hS_meas, hmap_pi, Measure.smul_apply, smul_eq_mul]
      rw [hpre_eq]
      have hc1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc.1.le
      have h1 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal c * ENNReal.ofReal c) ^ j :=
        one_le_pow₀ (by simpa using mul_le_mul' hc1 hc1)
      calc
        (volume : Measure (MarkVector j)) S = 1 * (volume : Measure (MarkVector j)) S := (one_mul _).symm
        _ ≤ ((ENNReal.ofReal c * ENNReal.ofReal c) ^ j) * (volume : Measure (MarkVector j)) S :=
              mul_le_mul' h1 le_rfl
    have hvol1 : (volume : Measure ℝ) (Set.Ioo (1 : ℝ) 2) = 1 := by
      rw [Real.volume_Ioo]; norm_num
    calc
      (volume : Measure (MarkVector j)) S
          = ∫⁻ c in Set.Ioo (1 : ℝ) 2, (volume : Measure (MarkVector j)) S ∂(volume : Measure ℝ) := by
            rw [setLIntegral_const, hvol1, mul_one]
      _ ≤ ∫⁻ c in Set.Ioo (1 : ℝ) 2,
            (∫⁻ v : MarkVector j, E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v)
              ∂(volume : Measure (MarkVector j))) ∂(volume : Measure ℝ) :=
            setLIntegral_mono' measurableSet_Ioo hsec
      _ ≤ ∫⁻ c : ℝ,
            (∫⁻ v : MarkVector j, E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v)
              ∂(volume : Measure (MarkVector j))) ∂(volume : Measure ℝ) := by
            conv_rhs => rw [← setLIntegral_univ]
            exact lintegral_mono_set (Set.subset_univ _)
  -- Upper bound via Tonelli: for every v, at most one c ∈ (1, 2) satisfies (c, v) ∈ E
  have hupper : (∫⁻ c : ℝ, ∫⁻ v : MarkVector j, E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v)
      ∂(volume : Measure (MarkVector j)) ∂(volume : Measure ℝ)) = 0 := by
    rw [lintegral_lintegral_swap (f := fun c v => E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v))
      (measurable_const.indicator hE_meas).aemeasurable]
    refine lintegral_eq_zero_iff (by fun_prop) |>.mpr ?_
    refine ae_of_all _ fun v => ?_
    have hsub : {c : ℝ | (c, v) ∈ E} ⊆ {fluidDelay s ρ v} := by
      intro c hc
      rcases hc with ⟨hc_mem, hcinv_adm, hcinv_delay⟩
      have hc_pos : 0 < c := by linarith [hc_mem.1]
      have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
      have hv_adm : admissibleMarks v := by
        refine ⟨fun i₁ i₂ hlt => ?_, fun i => ?_⟩
        · have h := hcinv_adm.1 hlt
          change c⁻¹ * (v i₂).1 < c⁻¹ * (v i₁).1 at h
          exact lt_of_mul_lt_mul_left h hcinv_pos.le
        · have h := hcinv_adm.2 i
          change 0 < c⁻¹ * (v i).1 ∧ 0 < c⁻¹ * (v i).2 at h
          exact ⟨pos_of_mul_pos_right h.1 hcinv_pos.le, pos_of_mul_pos_right h.2 hcinv_pos.le⟩
      have hsc := fluidDelay_scale hs hρ hcinv_pos hv_adm
      have hsmul_eq : (c⁻¹ : ℝ) • v = fun i => (c⁻¹ * (v i).1, c⁻¹ * (v i).2) := rfl
      rw [hsmul_eq, hsc] at hcinv_delay
      have hc_eq : c = fluidDelay s ρ v := by
        have := congrArg (c * ·) hcinv_delay
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_one] at this
        exact this.symm
      exact hc_eq
    have hnull : (volume : Measure ℝ) {c : ℝ | (c, v) ∈ E} = 0 :=
      measure_mono_null hsub (by simp)
    have hmeas_sec : MeasurableSet {c : ℝ | (c, v) ∈ E} :=
      hE_meas.preimage (measurable_id.prodMk measurable_const)
    have hind_eq : (fun c : ℝ => E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v)) =
        {c : ℝ | (c, v) ∈ E}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext c; by_cases hc : (c, v) ∈ E <;> simp [hc]
    change ∫⁻ c : ℝ, E.indicator (fun _ => (1 : ℝ≥0∞)) (c, v) ∂volume = 0
    rw [hind_eq, lintegral_indicator hmeas_sec, lintegral_one, Measure.restrict_apply_univ, hnull]
  exact le_antisymm (hlower.trans_eq hupper) bot_le

end FluidContinuity

section FluidPositivity

private lemma fluidAdvance_ge_sub (ρ t : ℝ) (w : List ℝ) :
    List.Forall₂ (fun u v => u - t ≤ v) w (fluidAdvance ρ t w) := by
  unfold fluidAdvance
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun u _ => ?_
  have h1 : u ≤ max u (waterLevel ρ t w) := le_max_left _ _
  have h2 : max u (waterLevel ρ t w) ≤ max (max u (waterLevel ρ t w)) t := le_max_left _ _
  linarith

private lemma fluidAdvance_nonneg (ρ t : ℝ) (w : List ℝ) :
    ∀ u ∈ fluidAdvance ρ t w, 0 ≤ u := by
  intro u hu
  unfold fluidAdvance at hu
  rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
  linarith [le_max_right (max x (waterLevel ρ t w)) t]

private lemma fluidInsert_nonneg {z : ℝ} (hz : 0 ≤ z) {w : List ℝ} (hw : ∀ u ∈ w, 0 ≤ u) :
    ∀ u ∈ fluidInsert z w, 0 ≤ u := by
  cases w with
  | nil => simp [fluidInsert]
  | cons a tl =>
    intro u hu
    unfold fluidInsert at hu
    have hmem := (List.perm_insertionSort (· ≤ ·) ((a + z) :: tl)).mem_iff.mp hu
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact add_nonneg (hw a (by simp)) hz
    · exact hw u (List.mem_cons_of_mem _ htl)

private lemma countP_ge_fluidInsert {Z thresh : ℝ} (hZ : thresh ≤ Z)
    {w : List ℝ} (hw_nn : ∀ u ∈ w, 0 ≤ u) (hw_sorted : w.Pairwise (· ≤ ·)) :
    min w.length (w.countP (fun u => decide (thresh ≤ u)) + 1) ≤
      (fluidInsert Z w).countP (fun u => decide (thresh ≤ u)) := by
  cases w with
  | nil => simp [fluidInsert]
  | cons a tl =>
    unfold fluidInsert
    have hperm : List.Perm (((a + Z) :: tl).insertionSort (· ≤ ·)) ((a + Z) :: tl) :=
      List.perm_insertionSort (· ≤ ·) _
    rw [hperm.countP_eq]
    simp only [List.countP_cons, List.length_cons]
    have ha_nn : 0 ≤ a := hw_nn a (by simp)
    have haZ : thresh ≤ a + Z := by linarith
    simp only [decide_eq_true_eq, haZ, ↓reduceIte]
    by_cases ha : thresh ≤ a
    · -- Since a :: tl is sorted and thresh ≤ a, EVERY element of tl is ≥ thresh!
      rw [List.pairwise_cons] at hw_sorted
      have hall : ∀ u ∈ tl, thresh ≤ u := fun u hu => ha.trans (hw_sorted.1 u hu)
      have hcnt : tl.countP (fun u => decide (thresh ≤ u)) = tl.length :=
        List.countP_eq_length.mpr fun u hu => decide_eq_true (hall u hu)
      simp only [ha, ↓reduceIte, hcnt]
      omega
    · simp only [ha, ↓reduceIte]
      omega

private lemma countP_ge_fluidAdvance {ρ t thresh : ℝ} {w : List ℝ} :
    w.countP (fun u => decide (thresh ≤ u)) ≤
      (fluidAdvance ρ t w).countP (fun u => decide (thresh - t ≤ u)) := by
  unfold fluidAdvance
  rw [List.countP_map]
  have hle : ∀ l : List ℝ,
      l.countP (fun u => decide (thresh ≤ u)) ≤
      l.countP (fun u => decide (thresh - t ≤ max (max u (waterLevel ρ t w)) t - t)) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons]
      by_cases hx : thresh ≤ x
      · have hx' : thresh - t ≤ max (max x (waterLevel ρ t w)) t - t := by
          have h1 : x ≤ max x (waterLevel ρ t w) := le_max_left _ _
          have h2 : max x (waterLevel ρ t w) ≤ max (max x (waterLevel ρ t w)) t := le_max_left _ _
          linarith
        simp only [decide_eq_true_eq, hx, hx', ↓reduceIte]; omega
      · simp only [decide_eq_true_eq, hx, ↓reduceIte]
        by_cases hx' : thresh - t ≤ max (max x (waterLevel ρ t w)) t - t
        · simp only [hx', ↓reduceIte]; omega
        · simp only [hx', ↓reduceIte]; omega
  exact hle w

private lemma countP_ge_after_fluidRun {ρ Z : ℝ} (_hZ : 0 ≤ Z) :
    ∀ (jobs : List (ℝ × ℝ)) (w : List ℝ) (k : ℕ) (M : ℝ),
      w.Pairwise (· ≤ ·) → (∀ u ∈ w, 0 ≤ u) →
      (∀ p ∈ jobs, p.2 = Z) →
      (∀ p ∈ jobs, 0 < p.1) → (jobs.map Prod.fst).Pairwise (· > ·) →
      (jobs.headD (0, 0)).1 ≤ M →
      k ≤ w.countP (fun u => decide (Z - M ≤ u)) →
      min w.length (k + jobs.length) ≤
        (fluidRun ρ jobs w).countP (fun u => decide (Z - (M + (jobs.headD (0, 0)).1) ≤ u)) := by
  intro jobs
  induction jobs with
  | nil =>
    intro w k M _ _ _ _ _ _ hk
    simp only [fluidRun, List.length_nil, add_zero, List.headD_nil, add_zero]
    exact (min_le_right _ _).trans hk
  | cons p rest ih =>
    intro w k M hw_sorted hw_nn hZ_eq hpos hanti hM hk
    rcases p with ⟨a, z⟩
    have hz : z = Z := hZ_eq (a, z) (by simp)
    rw [hz]
    simp only [fluidRun, List.length_cons, List.headD_cons]
    set nextA := (rest.headD (0, 0)).1
    have hdt_nn : 0 ≤ a - nextA := by
      cases rest with
      | nil => simpa [nextA] using (hpos (a, z) (by simp)).le
      | cons q _ =>
        simp only [List.map_cons, List.pairwise_cons] at hanti
        exact sub_nonneg.mpr (hanti.1 q.1 (by simp)).le
    have hnext_le_a : nextA ≤ a := by linarith
    have haM : a ≤ M := by simpa using hM
    have hM_nn : 0 ≤ M := (hpos (a, z) (by simp)).le.trans haM
    -- After fluidInsert Z w, countP (≥ Z - M) is ≥ min w.length (k + 1)
    have hins_cnt : min w.length (k + 1) ≤ (fluidInsert Z w).countP (fun u => decide (Z - M ≤ u)) := by
      have h1 := countP_ge_fluidInsert (Z := Z) (thresh := Z - M) (by linarith) hw_nn hw_sorted
      exact (min_le_min_left _ (Nat.add_le_add_right hk 1)).trans h1
    -- After fluidAdvance ρ (a - nextA), countP (≥ Z - (M + (a - nextA))) is ≥ min w.length (k + 1)
    have hadv_cnt : min w.length (k + 1) ≤
        (fluidAdvance ρ (a - nextA) (fluidInsert Z w)).countP
          (fun u => decide (Z - (M + (a - nextA)) ≤ u)) := by
      have h1 := countP_ge_fluidAdvance (ρ := ρ) (t := a - nextA) (thresh := Z - M) (w := fluidInsert Z w)
      have hrew : Z - M - (a - nextA) = Z - (M + (a - nextA)) := by ring
      rw [hrew] at h1
      exact hins_cnt.trans h1
    -- Apply ih on rest with k' = min w.length (k + 1), M' = M + (a - nextA)
    have hlen_adv : (fluidAdvance ρ (a - nextA) (fluidInsert Z w)).length = w.length := by
      rw [fluidAdvance_length, fluidInsert_length]
    have hnext_le_M' : nextA ≤ M + (a - nextA) := by
      have : 0 ≤ nextA := by
        cases rest with
        | nil => simp [nextA]
        | cons q _ => exact (hpos q (by simp)).le
      linarith
    have hih := ih (fluidAdvance ρ (a - nextA) (fluidInsert Z w)) (min w.length (k + 1)) (M + (a - nextA))
      (fluidAdvance_sorted ρ _ (fluidInsert_sorted _ _))
      (fluidAdvance_nonneg _ _ _)
      (fun q hq => hZ_eq q (List.mem_cons_of_mem _ hq))
      (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      (List.pairwise_cons.mp hanti).2
      hnext_le_M' hadv_cnt
    rw [hlen_adv] at hih
    have hrew2 : M + (a - nextA) + nextA = M + a := by ring
    rw [hrew2] at hih
    have hmin_le : min w.length (k + (rest.length + 1)) ≤ min w.length (min w.length (k + 1) + rest.length) := by
      omega
    exact hmin_le.trans hih

/-- Positivity of `fluidCoefficient s ρ α j` for any `0 < ρ < s`, `1 < α`, `j ≤ s`, and `s - j < ρ`.
    Covers both the noninteger regime (`j = s - ⌊ρ⌋₊`) and the integer regime (`j = s - k + 1`). -/
theorem fluidCoefficient_pos {s j : ℕ} {ρ α : ℝ} (hρ : 0 < ρ) (hρs : ρ < (s : ℝ))
    (hα : 1 < α) (hjs : j ≤ s) (hgap : ((s - j : ℕ) : ℝ) < ρ) :
    0 < fluidCoefficient s ρ α j := by
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    push Not at hj0
    have hj_eq : j = 0 := by omega
    subst hj_eq
    simp at hgap
    linarith
  have hs_pos : 1 ≤ s := hj_pos.trans hjs
  -- Construct an explicit admissible witness v₀ with 1 < fluidDelay s ρ v₀
  have hex : ∃ v₀ : MarkVector j, admissibleMarks v₀ ∧ 1 < fluidDelay s ρ v₀ := by
    by_cases hr : s = j
    · -- All s servers receive a large jump of size 5 at ages in [1, 2)
      set ε : ℝ := 1 / (2 * (s : ℝ))
      have hε_pos : 0 < ε := by positivity
      let v₀ : MarkVector j := fun i => (1 + ((j - 1 - i.1 : ℕ) : ℝ) * ε, 5)
      have hv₀_adm : admissibleMarks v₀ := by
        refine ⟨fun i₁ i₂ hlt => ?_, fun i => ⟨by positivity, by norm_num⟩⟩
        dsimp only [v₀]
        have hsub : j - 1 - i₂.1 < j - 1 - i₁.1 := by omega
        have hcast : ((j - 1 - i₂.1 : ℕ) : ℝ) < ((j - 1 - i₁.1 : ℕ) : ℝ) := by exact_mod_cast hsub
        nlinarith
      refine ⟨v₀, hv₀_adm, ?_⟩
      -- Every element of fluidRun is ≥ 5 - (a_0 + a_0) = 5 - 2 * a_0 > 1
      have ha0_le : ((List.ofFn v₀).headD (0, 0)).1 ≤ 3 / 2 := by
        have hhd : (List.ofFn v₀).headD (0, 0) = v₀ ⟨0, hj_pos⟩ := by
          have hget : (List.ofFn v₀)[0]'(by simp; omega) = v₀ ⟨0, hj_pos⟩ := List.getElem_ofFn (by simp; omega)
          cases h : List.ofFn v₀ with
          | nil => exact absurd (congrArg List.length h) (by simp; omega)
          | cons hd tl =>
            simp only [h] at hget
            exact hget
        rw [hhd]
        dsimp only [v₀]
        have hle : ((j - 1 - 0 : ℕ) : ℝ) * ε ≤ 1 / 2 := by
          dsimp only [ε]
          have h1 : ((j - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ s)
          have hs_pos' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
          rw [Nat.sub_zero, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      set res := fluidRun ρ (List.ofFn v₀) (List.replicate s 0)
      have hcnt := countP_ge_after_fluidRun (ρ := ρ) (Z := 5) (by norm_num) (List.ofFn v₀)
        (List.replicate s 0) 0 (3 / 2)
        (List.pairwise_replicate.mpr (Or.inr le_rfl))
        (fun u hu => by simp [List.mem_replicate.mp hu])
        (fun p hp => by rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; rfl)
        (fun p hp => by rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact (hv₀_adm.2 i).1)
        (by rw [List.map_ofFn, List.pairwise_ofFn]; intro i₁ i₂ hlt; exact hv₀_adm.1 hlt)
        ha0_le (Nat.zero_le _)
      have hcnt' : j ≤ res.countP (fun u => decide (5 - (3 / 2 + ((List.ofFn v₀).headD (0, 0)).1) ≤ u)) := by
        have hmin : min (List.replicate s (0 : ℝ)).length (0 + (List.ofFn v₀).length) = j := by
          simp [hr]
        rw [hmin] at hcnt
        exact hcnt
      have hres_len : res.length = j := by
        have hlen_run : ∀ (jobs : List (ℝ × ℝ)) (w : List ℝ), (fluidRun ρ jobs w).length = w.length := by
          intro jobs; induction jobs with
          | nil => intro w; rfl
          | cons p rest ih => intro w; simp only [fluidRun]; rw [ih, fluidAdvance_length, fluidInsert_length]
        rw [hlen_run, List.length_replicate, hr]
      have hall_ge : ∀ u ∈ res, 5 - (3 / 2 + ((List.ofFn v₀).headD (0, 0)).1) ≤ u := by
        have hEq : res.countP (fun u => decide (5 - (3 / 2 + ((List.ofFn v₀).headD (0, 0)).1) ≤ u)) = res.length :=
          le_antisymm (List.countP_le_length) (by rw [hres_len]; exact hcnt')
        intro u hu
        exact of_decide_eq_true (List.countP_eq_length.mp hEq u hu)
      unfold fluidDelay
      change 1 < res.headD 0
      cases hres : res with
      | nil => rw [hres] at hres_len; simp at hres_len; omega
      | cons hd tl =>
        have hhd := hall_ge hd (by rw [hres]; simp)
        simp only [List.headD_cons]
        linarith
    · -- Case r = s - j ≥ 1, with r < ρ!
      set r : ℕ := s - j
      have hr_pos : 1 ≤ r := by omega
      have hr_lt_ρ : (r : ℝ) < ρ := hgap
      have hr_pos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hrate_pos : 0 < ρ / (r : ℝ) - 1 := by
        rw [sub_pos, one_lt_div hr_pos']; exact hr_lt_ρ
      set a₀ : ℝ := 2 / (ρ / (r : ℝ) - 1)
      have ha₀_pos : 0 < a₀ := by positivity
      set ε : ℝ := 1 / (4 * (j : ℝ))
      have hε_pos : 0 < ε := by positivity
      set Z : ℝ := (ρ / (r : ℝ)) * a₀ + 2 * a₀ + 10
      have hZ_pos : 0 < Z := by positivity
      let v₀ : MarkVector j := fun i => (a₀ + ((j - 1 - i.1 : ℕ) : ℝ) * ε, Z)
      have hv₀_adm : admissibleMarks v₀ := by
        refine ⟨fun i₁ i₂ hlt => ?_, fun i => ⟨by positivity, hZ_pos⟩⟩
        dsimp only [v₀]
        have hsub : j - 1 - i₂.1 < j - 1 - i₁.1 := by omega
        have hcast : ((j - 1 - i₂.1 : ℕ) : ℝ) < ((j - 1 - i₁.1 : ℕ) : ℝ) := by exact_mod_cast hsub
        nlinarith
      refine ⟨v₀, hv₀_adm, ?_⟩
      -- Split List.ofFn v₀ into its init (first j - 1 jobs) and last job (a₀, Z)
      -- Even simpler: trace the fluidRun directly up to the last job!
      have hsplit_run : ∀ (jobs : List (ℝ × ℝ)) (last : ℝ × ℝ) (w : List ℝ),
          fluidRun ρ (jobs ++ [last]) w =
            fluidAdvance ρ last.1 (fluidInsert last.2
              (fluidRun ρ (jobs.map (fun p => (p.1 - last.1, p.2))) w)) := by
        intro jobs
        induction jobs with
        | nil => intro last w; rcases last with ⟨la, lz⟩; simp [fluidRun]
        | cons p rest ih =>
          intro last w
          rcases p with ⟨pa, pz⟩
          simp only [List.cons_append, List.map_cons, fluidRun]
          have hdt : pa - ((rest ++ [last]).headD (0, 0)).1 =
              (pa - last.1) - ((rest.map (fun q => (q.1 - last.1, q.2))).headD (0, 0)).1 := by
            cases rest with
            | nil => simp
            | cons q _ => simp
          rw [hdt]
          exact ih last _
      -- Express List.ofFn v₀ as init ++ [(a₀, Z)]
      let initJobs : List (ℝ × ℝ) := List.ofFn (fun i : Fin (j - 1) => v₀ ⟨i.1, by omega⟩)
      have hofFn_split : List.ofFn v₀ = initJobs ++ [(a₀, Z)] := by
        refine List.ext_getElem (by simp [initJobs]; omega) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_ofFn, List.getElem_append]
        by_cases hi : i < j - 1
        · have hlen_init : initJobs.length = j - 1 := by simp [initJobs]
          simp only [hlen_init, hi, ↓reduceDIte, initJobs, List.getElem_ofFn]
        · have hlen_init : initJobs.length = j - 1 := by simp [initJobs]
          have hi_eq : i = j - 1 := by simp at hi₁; omega
          simp only [hlen_init, hi, ↓reduceDIte, List.getElem_singleton]
          dsimp only [v₀]
          have hsub : j - 1 - i = 0 := by omega
          simp [hsub]
      unfold fluidDelay
      rw [hofFn_split, hsplit_run]
      set shifted := initJobs.map (fun p => (p.1 - a₀, p.2))
      set wPre := fluidRun ρ shifted (List.replicate s 0)
      set wIns := fluidInsert Z wPre
      -- Count elements ≥ Z - 1 in wIns
      have hsh_Z : ∀ p ∈ shifted, p.2 = Z := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
        rfl
      have hsh_pos : ∀ p ∈ shifted, 0 < p.1 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
        dsimp only [v₀]
        have hpos_i : 0 < j - 1 - i.1 := by omega
        have hcast : (0 : ℝ) < ((j - 1 - i.1 : ℕ) : ℝ) := by exact_mod_cast hpos_i
        nlinarith
      have hsh_anti : (shifted.map Prod.fst).Pairwise (· > ·) := by
        have hmap_eq : shifted.map Prod.fst =
            List.ofFn (fun i : Fin (j - 1) => (v₀ ⟨i.1, by omega⟩).1 - a₀) := by
          dsimp only [shifted, initJobs]
          rw [List.map_map, List.map_ofFn]; rfl
        rw [hmap_eq, List.pairwise_ofFn]
        intro i₁ i₂ hlt
        have h := hv₀_adm.1 (show (⟨i₁.1, by omega⟩ : Fin j) < ⟨i₂.1, by omega⟩ from hlt)
        linarith
      have hsh_hd : (shifted.headD (0, 0)).1 ≤ 1 / 4 := by
        cases hsh : shifted with
        | nil => norm_num
        | cons hd tl =>
          have hmem : hd ∈ shifted := by rw [hsh]; simp
          rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
          rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
          simp only [List.headD_cons, v₀]
          have hle : ((j - 1 - i.1 : ℕ) : ℝ) * ε ≤ 1 / 4 := by
            dsimp only [ε]
            have h1 : ((j - 1 - i.1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j - 1 - i.1 ≤ j)
            have hj_pos' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
      have hwPre_cnt : j - 1 ≤ wPre.countP (fun u => decide (Z - 1 / 2 ≤ u)) := by
        have hcnt := countP_ge_after_fluidRun (ρ := ρ) (Z := Z) hZ_pos.le shifted (List.replicate s 0) 0 (1 / 4)
          (List.pairwise_replicate.mpr (Or.inr le_rfl))
          (fun u hu => by simp [List.mem_replicate.mp hu])
          hsh_Z hsh_pos hsh_anti hsh_hd (Nat.zero_le _)
        have hlen_sh : shifted.length = j - 1 := by simp [shifted, initJobs]
        rw [List.length_replicate, zero_add, hlen_sh, min_eq_right (by omega : j - 1 ≤ s)] at hcnt
        refine hcnt.trans (List.countP_mono_left fun u _ hu => ?_)
        simp only [decide_eq_true_eq] at hu ⊢
        linarith
      have hwPre_sorted : wPre.Pairwise (· ≤ ·) := by
        have hrun_s : ∀ (js : List (ℝ × ℝ)) (w : List ℝ), w.Pairwise (· ≤ ·) → (fluidRun ρ js w).Pairwise (· ≤ ·) := by
          intro js; induction js with
          | nil => intro w hw; exact hw
          | cons _ _ ih => intro w _; exact ih _ (fluidAdvance_sorted ρ _ (fluidInsert_sorted _ _))
        exact hrun_s shifted _ (List.pairwise_replicate.mpr (Or.inr le_rfl))
      have hwPre_nn : ∀ u ∈ wPre, 0 ≤ u := by
        have hrun_nn : ∀ (js : List (ℝ × ℝ)) (w : List ℝ), (∀ u ∈ w, 0 ≤ u) → (∀ p ∈ js, 0 ≤ p.2) →
            ∀ u ∈ fluidRun ρ js w, 0 ≤ u := by
          intro js; induction js with
          | nil => intro w hw _; exact hw
          | cons p rest ih =>
            intro w hw hp
            exact ih _ (fluidAdvance_nonneg _ _ _) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        exact hrun_nn shifted _ (fun u hu => by simp [List.mem_replicate.mp hu])
          (fun p hp => by rw [hsh_Z p hp]; exact hZ_pos.le)
      have hwPre_len : wPre.length = s := by
        have hlen_run : ∀ (js : List (ℝ × ℝ)) (w : List ℝ), (fluidRun ρ js w).length = w.length := by
          intro js; induction js with
          | nil => intro w; rfl
          | cons _ _ ih => intro w; simp only [fluidRun]; rw [ih, fluidAdvance_length, fluidInsert_length]
        rw [hlen_run, List.length_replicate]
      have hwIns_cnt : j ≤ wIns.countP (fun u => decide (Z - 1 / 2 ≤ u)) := by
        have h1 := countP_ge_fluidInsert (Z := Z) (thresh := Z - 1 / 2) (by linarith) hwPre_nn hwPre_sorted
        rw [hwPre_len] at h1
        have h2 : j ≤ min s (wPre.countP (fun u => decide (Z - 1 / 2 ≤ u)) + 1) := by omega
        exact h2.trans h1
      have hwIns_len : wIns.length = s := by rw [fluidInsert_length, hwPre_len]
      have hwIns_nn : ∀ u ∈ wIns, 0 ≤ u := fluidInsert_nonneg hZ_pos.le hwPre_nn
      -- Now waterLevel ρ a₀ wIns ≥ y₀ := (ρ / r) * a₀!
      set y₀ : ℝ := (ρ / (r : ℝ)) * a₀
      have hy₀_lt_Z : y₀ < Z - 1 / 2 := by dsimp only [y₀, Z]; linarith
      have hwl_ge : y₀ ≤ waterLevel ρ a₀ wIns := by
        have hne : {y : ℝ | ρ * a₀ ≤ fillWork wIns y}.Nonempty :=
          fillWork_nonempty_set ρ a₀ wIns (fun hnil => by rw [hnil] at hwIns_len; simp at hwIns_len; omega)
        refine le_csInf hne fun y hy => ?_
        by_contra hlt
        push Not at hlt
        -- Bound fillWork wIns y: elements ≥ Z - 1/2 contribute 0; at most r remaining elements contribute ≤ max 0 y
        have hfill_le : fillWork wIns y ≤ (r : ℝ) * max 0 y := by
          unfold fillWork
          have hbound_list : ∀ (l : List ℝ), (∀ u ∈ l, 0 ≤ u) →
              (l.map (fun u => max 0 (y - u))).sum ≤
                ((l.length - l.countP (fun u => decide (Z - 1 / 2 ≤ u)) : ℕ) : ℝ) * max 0 y := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
              have hx_nn : 0 ≤ x := hl x (by simp)
              have ih' := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
              by_cases hx : Z - 1 / 2 ≤ x
              · simp only [decide_eq_true_eq, hx, ↓reduceIte]
                have hzero : max 0 (y - x) = 0 := max_eq_left (by linarith)
                rw [hzero, zero_add]
                have hsub : xs.length + 1 - (xs.countP (fun u => decide (Z - 1 / 2 ≤ u)) + 1) =
                    xs.length - xs.countP (fun u => decide (Z - 1 / 2 ≤ u)) := by omega
                rw [hsub]; exact ih'
              · simp only [decide_eq_true_eq, hx, ↓reduceIte, add_zero]
                have h1 : max 0 (y - x) ≤ max 0 y := max_le_max_left 0 (by linarith)
                have hcnt_le : xs.countP (fun u => decide (Z - 1 / 2 ≤ u)) ≤ xs.length := List.countP_le_length
                have hsub : xs.length + 1 - xs.countP (fun u => decide (Z - 1 / 2 ≤ u)) =
                    (xs.length - xs.countP (fun u => decide (Z - 1 / 2 ≤ u))) + 1 := by omega
                rw [hsub, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
                linarith
          have h1 := hbound_list wIns hwIns_nn
          have hsub_le : wIns.length - wIns.countP (fun u => decide (Z - 1 / 2 ≤ u)) ≤ r := by
            have hr_eq : r = s - j := rfl
            omega
          have hcast : ((wIns.length - wIns.countP (fun u => decide (Z - 1 / 2 ≤ u)) : ℕ) : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast hsub_le
          exact h1.trans (mul_le_mul_of_nonneg_right hcast (le_max_left _ _))
        have hr_max : (r : ℝ) * max 0 y < ρ * a₀ := by
          have hy₀_pos : 0 < y₀ := by positivity
          have hmax_lt : max 0 y < y₀ := max_lt hy₀_pos hlt
          have hprod : (r : ℝ) * y₀ = ρ * a₀ := by dsimp only [y₀]; field_simp [hr_pos'.ne']
          nlinarith
        linarith [Set.mem_setOf.mp hy]
      -- Every element of fluidAdvance ρ a₀ wIns is ≥ y₀ - a₀ = 2 > 1!
      have hadv_ne : fluidAdvance ρ a₀ wIns ≠ [] := by
        intro hnil
        have := fluidAdvance_length ρ a₀ wIns
        rw [hnil, hwIns_len] at this
        simp only [List.length_nil] at this
        omega
      cases hadv : fluidAdvance ρ a₀ wIns with
      | nil => exact absurd hadv hadv_ne
      | cons hd tl =>
        simp only [List.headD_cons]
        have hmem : hd ∈ fluidAdvance ρ a₀ wIns := by rw [hadv]; simp
        unfold fluidAdvance at hmem
        rcases List.mem_map.mp hmem with ⟨x, _, hEq⟩
        have hge : y₀ - a₀ ≤ hd := by
          rw [← hEq]
          have h1 : waterLevel ρ a₀ wIns ≤ max x (waterLevel ρ a₀ wIns) := le_max_right _ _
          have h2 : max x (waterLevel ρ a₀ wIns) ≤ max (max x (waterLevel ρ a₀ wIns)) a₀ := le_max_left _ _
          linarith
        have hy₀_sub : y₀ - a₀ = 2 := by
          dsimp only [y₀, a₀]
          have : (ρ / (r : ℝ)) * (2 / (ρ / (r : ℝ) - 1)) - 2 / (ρ / (r : ℝ) - 1) =
              (ρ / (r : ℝ) - 1) * (2 / (ρ / (r : ℝ) - 1)) := by ring
          rw [this, mul_div_cancel₀ _ hrate_pos.ne']
        linarith
  -- From open neighborhood of v₀, exhibit a positive-measure box inside the support
  rcases hex with ⟨v₀, hv₀_adm, hv₀_gt⟩
  have hopen := isOpen_admissible_fluidDelay_gt_one (j := j) hs_pos hρ
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨η, hη_pos, hball⟩ := hopen v₀ ⟨hv₀_adm, hv₀_gt⟩
  -- Shrink η so every z_i stays bounded above by Zmax
  set δ : ℝ := η / 2
  have hδ_pos : 0 < δ := by positivity
  let box : Set (MarkVector j) :=
    Set.univ.pi fun i : Fin j => Set.Ioo ((v₀ i).1 - δ) ((v₀ i).1 + δ) ×ˢ Set.Ioo ((v₀ i).2 - δ) ((v₀ i).2 + δ)
  have hbox_sub : box ⊆ {v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v} := by
    intro v hv
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hη_pos]
    intro i
    have hi := hv i (Set.mem_univ i)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · rw [abs_lt]; constructor <;> (dsimp only [δ] at hi; linarith [hi.1.1, hi.1.2])
    · rw [abs_lt]; constructor <;> (dsimp only [δ] at hi; linarith [hi.2.1, hi.2.2])
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun i => measurableSet_Ioo.prod measurableSet_Ioo
  have hbox_vol : 0 < (volume : Measure (MarkVector j)) box := by
    dsimp only [box]
    change 0 < (Measure.pi fun _ : Fin j => (volume : Measure (ℝ × ℝ))) _
    rw [Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    change (volume.prod volume) _ ≠ 0
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    have h2δ : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * δ) := ENNReal.ofReal_pos.mpr (by positivity)
    have h1 : (v₀ i).1 + δ - ((v₀ i).1 - δ) = 2 * δ := by ring
    have h2 : (v₀ i).2 + δ - ((v₀ i).2 - δ) = 2 * δ := by ring
    rw [h1, h2]
    exact (ENNReal.mul_pos h2δ.ne' h2δ.ne').ne'
  -- Positive uniform lower bound on the Pareto density over box
  set Mz : ℝ := 1 + Finset.univ.sup' ⟨⟨0, hj_pos⟩, Finset.mem_univ _⟩ (fun i : Fin j => (v₀ i).2 + δ)
  have hMz_pos : 0 < Mz := by
    have h0 : 0 < (v₀ ⟨0, hj_pos⟩).2 := (hv₀_adm.2 ⟨0, hj_pos⟩).2
    have hle : (v₀ ⟨0, hj_pos⟩).2 + δ ≤
        Finset.univ.sup' ⟨⟨0, hj_pos⟩, Finset.mem_univ _⟩ (fun i : Fin j => (v₀ i).2 + δ) :=
      Finset.le_sup' (fun i : Fin j => (v₀ i).2 + δ) (Finset.mem_univ _)
    linarith
  set c₀ : ℝ := (α * Mz ^ (-α - 1)) ^ j
  have hc₀_pos : 0 < c₀ := by positivity
  have hdens_ge : ∀ v ∈ box, ENNReal.ofReal c₀ ≤
      ∏ i : Fin j, ENNReal.ofReal (α * (v i).2 ^ (-α - 1)) := by
    intro v hv
    have hv_adm : admissibleMarks v := (hbox_sub hv).1
    have hterm : ∀ i : Fin j, ENNReal.ofReal (α * Mz ^ (-α - 1)) ≤ ENNReal.ofReal (α * (v i).2 ^ (-α - 1)) := by
      intro i
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have hv_pos : 0 < (v i).2 := (hv_adm.2 i).2
      have hv_le : (v i).2 ≤ Mz := by
        have h1 : (v i).2 < (v₀ i).2 + δ := (hv i (Set.mem_univ i)).2.2
        have h2 : (v₀ i).2 + δ ≤
            Finset.univ.sup' ⟨⟨0, hj_pos⟩, Finset.mem_univ _⟩ (fun k : Fin j => (v₀ k).2 + δ) :=
          Finset.le_sup' (fun k : Fin j => (v₀ k).2 + δ) (Finset.mem_univ i)
        linarith
      exact Real.rpow_le_rpow_of_nonpos hv_pos hv_le (by linarith)
    calc
      ENNReal.ofReal c₀ = ∏ _i : Fin j, ENNReal.ofReal (α * Mz ^ (-α - 1)) := by
        dsimp only [c₀]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
      _ ≤ ∏ i : Fin j, ENNReal.ofReal (α * (v i).2 ^ (-α - 1)) :=
            Finset.prod_le_prod' fun i _ => hterm i
  unfold fluidCoefficient
  calc
    (0 : ℝ≥0∞) < ENNReal.ofReal c₀ * (volume : Measure (MarkVector j)) box :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' hbox_vol.ne'
    _ = ∫⁻ _v in box, ENNReal.ofReal c₀ ∂(volume : Measure (MarkVector j)) := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ v in box,
          Set.indicator {v | admissibleMarks v ∧ 1 < fluidDelay s ρ v}
            (fun v => ∏ i : Fin j, ENNReal.ofReal (α * (v i).2 ^ (-α - 1))) v
          ∂(volume : Measure (MarkVector j)) := by
          refine setLIntegral_mono' hbox_meas fun v hv => ?_
          rw [Set.indicator_of_mem (hbox_sub hv)]
          exact hdens_ge v hv
    _ ≤ ∫⁻ v : MarkVector j,
          Set.indicator {v | admissibleMarks v ∧ 1 < fluidDelay s ρ v}
            (fun v => ∏ i : Fin j, ENNReal.ofReal (α * (v i).2 ^ (-α - 1))) v
          ∂(volume : Measure (MarkVector j)) := by
          conv_rhs => rw [← setLIntegral_univ]
          exact lintegral_mono_set (Set.subset_univ _)

end FluidPositivity

end

end FossHalfLoad

#print axioms FossHalfLoad.fluidDelay_scale
#print axioms FossHalfLoad.continuousOn_fluidDelay
#print axioms FossHalfLoad.volume_fluidDelay_eq_one_zero
#print axioms FossHalfLoad.fluidCoefficient_pos

