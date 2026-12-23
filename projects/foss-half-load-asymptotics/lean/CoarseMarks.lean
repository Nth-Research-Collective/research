import EnvelopeProb

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section DeterministicLink

private lemma foldl_range_eq_runFrom (s n : ℕ) (A B : ℤ → ℝ) (k : ℕ) :
    (List.range k).foldl
      (fun w (j : ℕ) => let i : ℤ := (j : ℤ) - (n : ℤ); queueStep (B i) (A i) w)
      (List.replicate s 0) =
    runFrom (fun j => A ((j : ℤ) - (n : ℤ))) (fun j => B ((j : ℤ) - (n : ℤ)))
      (List.replicate s 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rfl

private lemma coarse_fromEmpty_eq_runFrom (s n : ℕ) (A B : ℤ → ℝ) :
    fromEmpty s n A B =
      runFrom (fun j => A ((j : ℤ) - (n : ℤ))) (fun j => B ((j : ℤ) - (n : ℤ)))
        (List.replicate s 0) n :=
  foldl_range_eq_runFrom s n A B n

lemma sum_forward_eq_Ico (f : ℤ → ℝ) (n i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) :
    (∑ t ∈ Finset.range j, f ((t : ℤ) - (n : ℤ))) -
      (∑ t ∈ Finset.range i, f ((t : ℤ) - (n : ℤ))) =
      ∑ z ∈ Finset.Ico (-((n - i : ℕ) : ℤ)) (-((n - j : ℕ) : ℤ)), f z := by
  have hsub : Finset.range i ⊆ Finset.range j := Finset.range_mono hij
  have hsdiff : Finset.range j \ Finset.range i = Finset.Ico i j := by
    ext t; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]
  refine Finset.sum_bij (fun t _ => (t : ℤ) - (n : ℤ)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_Ico] at ht ⊢
    omega
  · intro t₁ _ t₂ _ h
    omega
  · intro z hz
    simp only [Finset.mem_Ico] at hz
    refine ⟨(z + (n : ℤ)).toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ico]; omega
    · omega
  · intro t _; rfl

/-- Existence of valid deterministic parameters `(c', δ₀, e₀)` for `EnvelopePath.runFrom_work_envelope`. -/
lemma envelope_params_exist {r : ℕ} {ρ c : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hc : 0 < c) (hc_drift : c < (r : ℝ) - ρ) :
    ∃ c' δ₀ e₀ : ℝ, 0 < δ₀ ∧ 0 < e₀ ∧
      ∀ δ e : ℝ, 0 < δ → δ ≤ δ₀ → 0 < e → e ≤ e₀ →
        0 ≤ c / (r : ℝ) + δ + e ∧
        c / (r : ℝ) + δ + e ≤ 1 ∧
        c / (2 * (r : ℝ)) ≤ c / (r : ℝ) + δ ∧
        c / 2 ≤ c' ∧
        ((r : ℝ) - 1) * (c / (r : ℝ) + δ + e) ≤ c' ∧
        c' + (1 + (r : ℝ)) * e ≤ c ∧
        c ≤ (r : ℝ) - ρ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc_lt_r : c < (r : ℝ) := by linarith
  have hcr_lt1 : c / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr hc_lt_r
  let c' : ℝ := c - c / (2 * (r : ℝ))
  let δ₀ : ℝ := min ((1 - c / (r : ℝ)) / 4) (c / (4 * (r : ℝ) * ((r : ℝ) + 1)))
  let e₀ : ℝ := min ((1 - c / (r : ℝ)) / 4) (c / (4 * (r : ℝ) * ((r : ℝ) + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by positivity)
  have he₀ : 0 < e₀ := lt_min (by linarith) (by positivity)
  refine ⟨c', δ₀, e₀, hδ₀, he₀, fun δ e hδ hδ_le he he_le => ?_⟩
  have hδ1 : δ ≤ (1 - c / (r : ℝ)) / 4 := hδ_le.trans (min_le_left _ _)
  have he1 : e ≤ (1 - c / (r : ℝ)) / 4 := he_le.trans (min_le_left _ _)
  have hδ2 : δ ≤ c / (4 * (r : ℝ) * ((r : ℝ) + 1)) := hδ_le.trans (min_le_right _ _)
  have he2 : e ≤ c / (4 * (r : ℝ) * ((r : ℝ) + 1)) := he_le.trans (min_le_right _ _)
  refine ⟨by positivity, by linarith, ?_, ?_, ?_, ?_, hc_drift.le⟩
  · have : c / (2 * (r : ℝ)) ≤ c / (r : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith
    linarith
  · dsimp only [c']
    have : c / (2 * (r : ℝ)) ≤ c / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · dsimp only [c']
    have h1 : ((r : ℝ) - 1) * (c / (r : ℝ)) = c - c / (r : ℝ) := by field_simp [hr_pos.ne']
    have h2 : ((r : ℝ) - 1) * (δ + e) ≤ ((r : ℝ) + 1) * (2 * (c / (4 * (r : ℝ) * ((r : ℝ) + 1)))) := by
      have hrm1 : 0 ≤ (r : ℝ) - 1 := by linarith
      have hde : δ + e ≤ 2 * (c / (4 * (r : ℝ) * ((r : ℝ) + 1))) := by linarith
      exact mul_le_mul (by linarith) hde (by positivity) (by positivity)
    have h3 : ((r : ℝ) + 1) * (2 * (c / (4 * (r : ℝ) * ((r : ℝ) + 1)))) = c / (2 * (r : ℝ)) := by
      have hrp : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr_pos.ne', hrp]
      ring
    have hmul : ((r : ℝ) - 1) * (c / (r : ℝ) + δ + e) =
        ((r : ℝ) - 1) * (c / (r : ℝ)) + ((r : ℝ) - 1) * (δ + e) := by ring
    have hhalf : c / (r : ℝ) = 2 * (c / (2 * (r : ℝ))) := by field_simp [hr_pos.ne']
    linarith
  · dsimp only [c']
    have h1 : (1 + (r : ℝ)) * e ≤ (1 + (r : ℝ)) * (c / (4 * (r : ℝ) * ((r : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    have h2 : (1 + (r : ℝ)) * (c / (4 * (r : ℝ) * ((r : ℝ) + 1))) = c / (4 * (r : ℝ)) := by
      have hrp : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr_pos.ne', hrp]
      ring
    have h3 : c / (4 * (r : ℝ)) ≤ c / (2 * (r : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma replicate_zero_sorted (m : ℕ) : (List.replicate m (0 : ℝ)).Pairwise (· ≤ ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun y hy => by rw [List.eq_of_mem_replicate hy], ih⟩

private lemma headD_le_sum_div_length {w : List ℝ} (hs : w.Pairwise (· ≤ ·)) (hl : 0 < w.length) :
    w.headD 0 ≤ w.sum / (w.length : ℝ) := by
  have hl' : (0 : ℝ) < (w.length : ℝ) := by exact_mod_cast hl
  rw [le_div_iff₀ hl']
  cases w with
  | nil => simp at hl
  | cons x xs =>
    have hall : ∀ y ∈ x :: xs, x ≤ y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 y hy'
    have hsum : ∀ l : List ℝ, (∀ y ∈ l, x ≤ y) → (l.length : ℝ) * x ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons u l ih =>
        intro h
        have hu := h u (List.mem_cons_self ..)
        have htl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
    have := hsum (x :: xs) hall
    simpa [List.headD, mul_comm] using this

/-- Deterministic coarse-mark exclusion: on `EnvelopeGoodEvent`, if at most `s - r` past customers
    exceed `δ * (x + l)` on every finite horizon, then the waiting time is at most `(c / r) * x`. -/
theorem fromEmpty_headD_le_of_few_coarse_marks {Ω : Type*} {A B : ℤ → Ω → ℝ}
    {s r : ℕ} {ρ c c' δ e x : ℝ} {ω : Ω}
    (hr : 0 < r) (hrs : r ≤ s) (hx : 0 ≤ x)
    (hc_nn : 0 ≤ c) (hδ_nn : 0 ≤ δ) (he_nn : 0 ≤ e)
    (hA : ∀ i, 0 ≤ A i ω) (hB : ∀ i, 0 ≤ B i ω)
    (hslope : 0 ≤ c / (r : ℝ) + δ + e) (hslope' : c / (r : ℝ) + δ + e ≤ 1)
    (hstart' : c / (2 * (r : ℝ)) ≤ c / (r : ℝ) + δ) (hc' : c / 2 ≤ c')
    (hzero : ((r : ℝ) - 1) * (c / (r : ℝ) + δ + e) ≤ c')
    (hsmall : c' + (1 + (r : ℝ)) * e ≤ c) (hdrift : c ≤ (r : ℝ) - ρ)
    (hgood : ω ∈ EnvelopeGoodEvent A B ρ δ e x)
    (n : ℕ)
    (hfew : ((Finset.Icc (1 : ℕ) n).filter (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card ≤ s - r) :
    (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).headD 0 ≤ (c / (r : ℝ)) * x := by
  classical
  let A_fwd : ℕ → ℝ := fun j => A ((j : ℤ) - (n : ℤ)) ω
  let B_fwd : ℕ → ℝ := fun j => B ((j : ℤ) - (n : ℤ)) ω
  let isDel : ℕ → Bool := fun j =>
    decide (j < n ∧ δ * (x + ((n - j : ℕ) : ℝ)) < B_fwd j)
  let B_del : ℕ → ℝ := fun j => if isDel j then 0 else B_fwd j
  have hdel_le : delCount isDel n ≤ s - r := by
    have hdel_gen : ∀ (f : ℕ → Bool) (m : ℕ),
        delCount f m = ((Finset.range m).filter (fun j => f j = true)).card := by
      intro f m
      induction m with
      | zero => simp [delCount]
      | succ m ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        unfold delCount at ih ⊢
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        by_cases hm : f m = true
        · simp [hm, Finset.card_insert_of_notMem]
        · simp [hm]
    rw [hdel_gen isDel n]
    have hbij : ((Finset.range n).filter (fun j => isDel j = true)).card ≤
        ((Finset.Icc (1 : ℕ) n).filter (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card := by
      refine Finset.card_le_card_of_injOn (fun j => n - j) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, isDel, decide_eq_true_eq] at hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hidx : (j : ℤ) - (n : ℤ) = -((n - j : ℕ) : ℤ) := by omega
        simpa [B_fwd, hidx] using hj.2.2
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        dsimp only at h
        omega
    exact hbij.trans hfew
  have h0_tr : List.Forall₂ (· ≤ ·)
      (tracked (List.replicate r (0 : ℝ)).length (List.replicate s (0 : ℝ)).length (List.replicate s (0 : ℝ)))
      (List.replicate r (0 : ℝ)) := by
    have htr_eq : tracked (List.replicate r (0 : ℝ)).length (List.replicate s (0 : ℝ)).length
        (List.replicate s (0 : ℝ)) = List.replicate r (0 : ℝ) := by
      simp only [List.length_replicate]
      unfold tracked
      rw [List.take_replicate, List.drop_replicate, min_eq_left le_rfl]
      congr 1; omega
    rw [htr_eq]
    exact List.forall₂_same.mpr (fun _ _ => le_rfl)
  have hrank : (runFrom A_fwd B_fwd (List.replicate s 0) n).headD 0 ≤
      (runFrom A_fwd B_del (List.replicate r 0) n).headD 0 := by
    have := headD_runFrom_le_of_delCount A_fwd B_fwd isDel
      (List.replicate s 0) (List.replicate r 0)
      (replicate_zero_sorted s) (replicate_zero_sorted r)
      (by simp [hr]) (fun i _ => hB _) h0_tr n (by simp; omega)
    exact this
  let T_fwd : ℕ → ℝ := fun k => ∑ t ∈ Finset.range k, A_fwd t
  let S_fwd : ℕ → ℝ := fun k => ∑ t ∈ Finset.range k, B_del t
  have hT_rec : ∀ k, T_fwd (k + 1) = T_fwd k + A_fwd k := fun k => Finset.sum_range_succ _ _
  have hS_rec : ∀ k, S_fwd (k + 1) = S_fwd k + B_del k := fun k => Finset.sum_range_succ _ _
  have hB_cap : ∀ j < n, B_del j ≤ δ * (x + ((n : ℝ) - j)) := by
    intro j hj
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj.le
    by_cases hd : isDel j = true
    · simp only [B_del, hd, ↓reduceIte]
      have hpos_x : 0 ≤ x + ((n : ℝ) - j) := by rw [← hcast]; positivity
      exact mul_nonneg hδ_nn hpos_x
    · simp only [B_del, hd, Bool.false_eq_true, ↓reduceIte]
      simp only [isDel, decide_eq_true_eq, not_and, not_lt] at hd
      rw [← hcast]
      exact hd hj
  have hgap_env : ∀ i j : ℕ, i ≤ j → j ≤ n →
      (j : ℝ) - i - e * (x + ((n : ℝ) - i)) ≤ T_fwd j - T_fwd i := by
    intro i j hij hjn
    by_cases heq : i = j
    · subst heq
      have hpos : 0 ≤ x + ((n : ℝ) - i) := by
        have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
      have he_mul : 0 ≤ e * (x + ((n : ℝ) - i)) := mul_nonneg he_nn hpos
      linarith
    · have hlt : i < j := lt_of_le_of_ne hij heq
      have hsum := sum_forward_eq_Ico (fun z => A z ω) n i j hij hjn
      change T_fwd j - T_fwd i = _ at hsum
      rw [hsum]
      have hgood_gap := hgood.2 (n - i) (n - j) (by omega)
      have hcast1 : ((n - i : ℕ) : ℝ) - ((n - j : ℕ) : ℝ) = (j : ℝ) - i := by
        rw [Nat.cast_sub (hij.trans hjn), Nat.cast_sub hjn]; ring
      have hcast2 : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (hij.trans hjn)
      rw [hcast1, hcast2] at hgood_gap
      exact hgood_gap
  have hserv_env : ∀ i j : ℕ, i ≤ j → j ≤ n →
      S_fwd j - S_fwd i ≤ ρ * ((j : ℝ) - i) + e * (x + ((n : ℝ) - i)) := by
    intro i j hij hjn
    by_cases heq : i = j
    · subst heq
      have hpos : 0 ≤ x + ((n : ℝ) - i) := by
        have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
      have he_mul : 0 ≤ e * (x + ((n : ℝ) - i)) := mul_nonneg he_nn hpos
      linarith
    · have hlt : i < j := lt_of_le_of_ne hij heq
      have hsub : Finset.range i ⊆ Finset.range j := Finset.range_mono hij
      have hsdiff : Finset.range j \ Finset.range i = Finset.Ico i j := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
      have hS_diff : S_fwd j - S_fwd i = ∑ t ∈ Finset.Ico i j, B_del t := by
        dsimp only [S_fwd]; rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]
      rw [hS_diff]
      have hterm_le : ∑ t ∈ Finset.Ico i j, B_del t ≤
          ∑ t ∈ Finset.Ico i j,
            Set.indicator {ω' | B ((t : ℤ) - (n : ℤ)) ω' ≤
              δ * (x + ((-((t : ℤ) - (n : ℤ)) : ℤ) : ℝ))} (B ((t : ℤ) - (n : ℤ))) ω := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htn : t < n := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hjn
        have hneg : -((t : ℤ) - (n : ℤ)) = ((n - t : ℕ) : ℤ) := by omega
        by_cases hd : isDel t = true
        · simp only [B_del, hd, ↓reduceIte]
          by_cases hm : ω ∈ {ω' | B ((t : ℤ) - (n : ℤ)) ω' ≤
              δ * (x + ((-((t : ℤ) - (n : ℤ)) : ℤ) : ℝ))}
          · rw [Set.indicator_of_mem hm]; exact hB _
          · rw [Set.indicator_of_notMem hm]
        · simp only [B_del, hd, Bool.false_eq_true, ↓reduceIte]
          simp only [isDel, decide_eq_true_eq, not_and, not_lt] at hd
          have hm : ω ∈ {ω' | B ((t : ℤ) - (n : ℤ)) ω' ≤
              δ * (x + ((-((t : ℤ) - (n : ℤ)) : ℤ) : ℝ))} := by
            change B ((t : ℤ) - (n : ℤ)) ω ≤ _
            rw [hneg]
            simpa [B_fwd] using hd htn
          rw [Set.indicator_of_mem hm]
      have hbij : ∑ t ∈ Finset.Ico i j,
            Set.indicator {ω' | B ((t : ℤ) - (n : ℤ)) ω' ≤
              δ * (x + ((-((t : ℤ) - (n : ℤ)) : ℤ) : ℝ))} (B ((t : ℤ) - (n : ℤ))) ω =
          ∑ z ∈ Finset.Ico (-((n - i : ℕ) : ℤ)) (-((n - j : ℕ) : ℤ)),
            Set.indicator {ω' | B z ω' ≤ δ * (x + ((-z : ℤ) : ℝ))} (B z) ω := by
        have := sum_forward_eq_Ico
          (fun z => Set.indicator {ω' | B z ω' ≤ δ * (x + ((-z : ℤ) : ℝ))} (B z) ω) n i j hij hjn
        rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff] at this
        exact this
      have hgood_serv := hgood.1 (n - i) (n - j) (by omega)
      have hcast1 : ((n - i : ℕ) : ℝ) - ((n - j : ℕ) : ℝ) = (j : ℝ) - i := by
        rw [Nat.cast_sub (hij.trans hjn), Nat.cast_sub hjn]; ring
      have hcast2 : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (hij.trans hjn)
      rw [hcast1, hcast2] at hgood_serv
      exact hterm_le.trans (hbij.trans_le hgood_serv)
  have hsum_le : (runFrom A_fwd B_del (List.replicate r 0) n).sum ≤ c * x := by
    have henv := runFrom_work_envelope A_fwd B_del T_fwd S_fwd (List.replicate r 0) n r
      x ρ c c' δ e hr (List.length_replicate) (replicate_zero_sorted r)
      (fun y hy => by rw [List.eq_of_mem_replicate hy])
      (fun j => hA _) hT_rec hS_rec hx hslope hslope'
      (fun y hy => by
        rw [List.eq_of_mem_replicate hy]
        have hcr_nn : 0 ≤ c / (2 * (r : ℝ)) := by positivity
        exact mul_nonneg hcr_nn (by positivity))
      hstart' hc' hzero hsmall hdrift hB_cap hgap_env hserv_env n le_rfl
    simpa using henv
  have hhead_del : (runFrom A_fwd B_del (List.replicate r 0) n).headD 0 ≤ (c / (r : ℝ)) * x := by
    have h1 := headD_le_sum_div_length (runFrom_sorted A_fwd B_del _ (replicate_zero_sorted r) n)
      (by rw [runFrom_length, List.length_replicate]; exact hr)
    rw [runFrom_length, List.length_replicate] at h1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    calc
      (runFrom A_fwd B_del (List.replicate r 0) n).headD 0
          ≤ (runFrom A_fwd B_del (List.replicate r 0) n).sum / (r : ℝ) := h1
      _ ≤ (c * x) / (r : ℝ) := div_le_div_of_nonneg_right hsum_le hr_pos.le
      _ = (c / (r : ℝ)) * x := by ring
  rw [coarse_fromEmpty_eq_runFrom]
  exact hrank.trans hhead_del

/-- Deterministic total-work envelope when there are NO coarse marks (`r = s`). -/
theorem fromEmpty_sum_le_of_no_coarse_marks {Ω : Type*} {A B : ℤ → Ω → ℝ}
    {s : ℕ} {ρ c c' δ e x : ℝ} {ω : Ω}
    (hs : 0 < s) (hx : 0 ≤ x)
    (hc_nn : 0 ≤ c) (he_nn : 0 ≤ e)
    (hA : ∀ i, 0 ≤ A i ω)
    (hslope : 0 ≤ c / (s : ℝ) + δ + e) (hslope' : c / (s : ℝ) + δ + e ≤ 1)
    (hstart' : c / (2 * (s : ℝ)) ≤ c / (s : ℝ) + δ) (hc' : c / 2 ≤ c')
    (hzero : ((s : ℝ) - 1) * (c / (s : ℝ) + δ + e) ≤ c')
    (hsmall : c' + (1 + (s : ℝ)) * e ≤ c) (hdrift : c ≤ (s : ℝ) - ρ)
    (hgood : ω ∈ EnvelopeGoodEvent A B ρ δ e x)
    (n : ℕ)
    (hno : ∀ l : ℕ, 1 ≤ l → l ≤ n → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))) :
    (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).sum ≤ c * x := by
  let A_fwd : ℕ → ℝ := fun j => A ((j : ℤ) - (n : ℤ)) ω
  let B_fwd : ℕ → ℝ := fun j => B ((j : ℤ) - (n : ℤ)) ω
  let T_fwd : ℕ → ℝ := fun k => ∑ t ∈ Finset.range k, A_fwd t
  let S_fwd : ℕ → ℝ := fun k => ∑ t ∈ Finset.range k, B_fwd t
  have hrep_sorted : (List.replicate s (0 : ℝ)).Pairwise (· ≤ ·) := replicate_zero_sorted s
  have hB_cap : ∀ j < n, B_fwd j ≤ δ * (x + ((n : ℝ) - j)) := by
    intro j hj
    have hidx : (j : ℤ) - (n : ℤ) = -((n - j : ℕ) : ℤ) := by omega
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj.le
    rw [← hcast]
    simpa [B_fwd, hidx] using hno (n - j) (by omega) (by omega)
  have hgap_env : ∀ i j : ℕ, i ≤ j → j ≤ n →
      (j : ℝ) - i - e * (x + ((n : ℝ) - i)) ≤ T_fwd j - T_fwd i := by
    intro i j hij hjn
    by_cases heq : i = j
    · subst heq
      have hpos : 0 ≤ x + ((n : ℝ) - i) := by
        have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
      have := mul_nonneg he_nn hpos
      linarith
    · have hsum := sum_forward_eq_Ico (fun z => A z ω) n i j hij hjn
      change T_fwd j - T_fwd i = _ at hsum
      rw [hsum]
      have hgood_gap := hgood.2 (n - i) (n - j) (by omega)
      have hcast1 : ((n - i : ℕ) : ℝ) - ((n - j : ℕ) : ℝ) = (j : ℝ) - i := by
        rw [Nat.cast_sub (hij.trans hjn), Nat.cast_sub hjn]; ring
      have hcast2 : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (hij.trans hjn)
      rw [hcast1, hcast2] at hgood_gap
      exact hgood_gap
  have hserv_env : ∀ i j : ℕ, i ≤ j → j ≤ n →
      S_fwd j - S_fwd i ≤ ρ * ((j : ℝ) - i) + e * (x + ((n : ℝ) - i)) := by
    intro i j hij hjn
    by_cases heq : i = j
    · subst heq
      have hpos : 0 ≤ x + ((n : ℝ) - i) := by
        have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
        linarith
      have := mul_nonneg he_nn hpos
      linarith
    · have hsub : Finset.range i ⊆ Finset.range j := Finset.range_mono hij
      have hsdiff : Finset.range j \ Finset.range i = Finset.Ico i j := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
      have hS_diff : S_fwd j - S_fwd i = ∑ t ∈ Finset.Ico i j, B_fwd t := by
        dsimp only [S_fwd]; rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]
      rw [hS_diff]
      have hterm_eq : ∑ t ∈ Finset.Ico i j, B_fwd t =
          ∑ t ∈ Finset.Ico i j,
            Set.indicator {ω' | B ((t : ℤ) - (n : ℤ)) ω' ≤
              δ * (x + ((-((t : ℤ) - (n : ℤ)) : ℤ) : ℝ))} (B ((t : ℤ) - (n : ℤ))) ω := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htn : t < n := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hjn
        have hneg : -((t : ℤ) - (n : ℤ)) = ((n - t : ℕ) : ℤ) := by omega
        have hm : ω ∈ {ω' | B ((t : ℤ) - (n : ℤ)) ω' ≤
            δ * (x + ((-((t : ℤ) - (n : ℤ)) : ℤ) : ℝ))} := by
          change B ((t : ℤ) - (n : ℤ)) ω ≤ _
          rw [hneg]
          have h1 := hB_cap t htn
          have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := Nat.cast_sub htn.le
          simpa [B_fwd, hcast] using h1
        rw [Set.indicator_of_mem hm]
      have hbij : ∑ t ∈ Finset.Ico i j,
            Set.indicator {ω' | B ((t : ℤ) - (n : ℤ)) ω' ≤
              δ * (x + ((-((t : ℤ) - (n : ℤ)) : ℤ) : ℝ))} (B ((t : ℤ) - (n : ℤ))) ω =
          ∑ z ∈ Finset.Ico (-((n - i : ℕ) : ℤ)) (-((n - j : ℕ) : ℤ)),
            Set.indicator {ω' | B z ω' ≤ δ * (x + ((-z : ℤ) : ℝ))} (B z) ω := by
        have := sum_forward_eq_Ico
          (fun z => Set.indicator {ω' | B z ω' ≤ δ * (x + ((-z : ℤ) : ℝ))} (B z) ω) n i j hij hjn
        rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff] at this
        exact this
      have hgood_serv := hgood.1 (n - i) (n - j) (by omega)
      have hcast1 : ((n - i : ℕ) : ℝ) - ((n - j : ℕ) : ℝ) = (j : ℝ) - i := by
        rw [Nat.cast_sub (hij.trans hjn), Nat.cast_sub hjn]; ring
      have hcast2 : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (hij.trans hjn)
      rw [hcast1, hcast2] at hgood_serv
      rw [hterm_eq, hbij]
      exact hgood_serv
  rw [coarse_fromEmpty_eq_runFrom]
  have henv := runFrom_work_envelope A_fwd B_fwd T_fwd S_fwd (List.replicate s 0) n s
    x ρ c c' δ e hs (List.length_replicate) hrep_sorted
    (fun y hy => by rw [List.eq_of_mem_replicate hy])
    (fun j => hA _) (fun k => Finset.sum_range_succ _ _) (fun k => Finset.sum_range_succ _ _)
    hx hslope hslope'
    (fun y hy => by
      rw [List.eq_of_mem_replicate hy]
      exact mul_nonneg (by positivity) (by positivity))
    hstart' hc' hzero hsmall hdrift hB_cap hgap_env hserv_env n le_rfl
  simpa using henv

end DeterministicLink

section ProbabilisticConsequences

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lemma `lem:coarse-marks` (`bounded.tex`): for any `r > ρ` with `r ≤ s`, any threshold `η > 0`,
    and any polynomial order `Q > 0`, waiting longer than `η * x` with at most `s - r` coarse marks
    exceeding `δ * (x + l)` has probability `O(x ^ (-Q))`. -/
theorem coarse_marks_exclusion_prob {A B : ℤ → Ω → ℝ} {s r : ℕ} {ρ α η Q : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hρ : 0 < ρ) (hρr : ρ < (r : ℝ))
    (hα : 1 < α) (hη : 0 < η) (hQ_pos : 0 < Q)
    (hQ : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0))) :
    ∃ δ_max > 0, ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ_max →
      ∀ᶠ x in atTop,
        μ ({ω | ENNReal.ofReal (η * x) < wait s A B ω} ∩
           {ω | ∀ n : ℕ, ((Finset.Icc (1 : ℕ) n).filter
             (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card ≤ s - r}) ≤
          ENNReal.ofReal (C * x ^ (-Q)) := by
  classical
  let c : ℝ := min (η * (r : ℝ) / 2) (((r : ℝ) - ρ) / 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hc_pos : 0 < c := lt_min (by positivity) (by linarith)
  have hc_drift : c < (r : ℝ) - ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc_eta : c / (r : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ hr_pos]
    have h1 : c ≤ η * (r : ℝ) / 2 := min_le_left _ _
    linarith
  obtain ⟨c', δ₀, e₀, hδ₀, he₀, hparams⟩ := envelope_params_exist hr hρ hc_pos hc_drift
  obtain ⟨δ_prob, hδ_prob, C, hC, hev_prob⟩ := envelope_good_event_prob hα he₀ hQ_pos hQ hF
  refine ⟨min δ₀ δ_prob, lt_min hδ₀ hδ_prob, C, hC, fun δ hδ_pos hδ_le => ?_⟩
  have hδ_le0 : δ ≤ δ₀ := hδ_le.trans (min_le_left _ _)
  have hδ_lep : δ ≤ δ_prob := hδ_le.trans (min_le_right _ _)
  have hp := hparams δ e₀ hδ_pos hδ_le0 he₀ le_rfl
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 :=
    ae_iff.mp hAB_nn
  filter_upwards [hev_prob δ hδ_pos hδ_lep, eventually_gt_atTop (0 : ℝ)] with x hx_prob hx_pos
  have hsub :
      ({ω | ENNReal.ofReal (η * x) < wait s A B ω} ∩
       {ω | ∀ n : ℕ, ((Finset.Icc (1 : ℕ) n).filter
         (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card ≤ s - r}) ⊆
      (EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ ∪
      {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := by
    intro ω ⟨hwait, hfew⟩
    by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
    · left
      intro hgood
      have hle_all : ∀ n : ℕ,
          ENNReal.ofReal ((fromEmpty s n (fun i => A i ω) (fun i => B i ω)).headD 0) ≤
            ENNReal.ofReal ((c / (r : ℝ)) * x) := fun n =>
        ENNReal.ofReal_le_ofReal
          (fromEmpty_headD_le_of_few_coarse_marks hr hrs hx_pos.le hc_pos.le hδ_pos.le he₀.le
            hnn.1 hnn.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
            hp.2.2.2.2.2.2 hgood n (hfew n))
      have hwait_le : wait s A B ω ≤ ENNReal.ofReal ((c / (r : ℝ)) * x) := iSup_le hle_all
      have hlt : (c / (r : ℝ)) * x < η * x := by nlinarith
      have hlt_enn : ENNReal.ofReal ((c / (r : ℝ)) * x) < ENNReal.ofReal (η * x) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hlt
      exact not_lt_of_ge hwait_le (hlt_enn.trans hwait)
    · right; exact hnn
  calc
    μ _ ≤ μ ((EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ ∪
          {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}) := measure_mono hsub
    _ ≤ μ (EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ +
          μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := measure_union_le _ _
    _ = μ (EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ := by rw [hnull, add_zero]
    _ ≤ ENNReal.ofReal (C * x ^ (-Q)) := hx_prob

/-- Lemma 1 untruncated bound (`foundations.tex`): for any `0 < c < s - ρ`,
    the stationary total workload satisfies `P(∃ n, (fromEmpty s n).sum > c * x) = O(H(x))`. -/
theorem stationary_sum_tail_O_H {A B : ℤ → Ω → ℝ} {s : ℕ} {ρ α c : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hc : 0 < c) (hc_drift : c < (s : ℝ) - ρ) (hα : 1 < α)
    (hQ : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0))) :
    ∃ C > 0, ∀ᶠ x in atTop,
      μ {ω | ∃ n : ℕ, c * x < (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).sum} ≤
        ENNReal.ofReal (C * H (tail μ (B 0)) x) := by
  obtain ⟨c', δ₀, e₀, hδ₀, he₀, hparams⟩ := envelope_params_exist hs hρ hc hc_drift
  obtain ⟨δ_prob, hδ_prob, C_env, hC_env, hev_prob⟩ :=
    envelope_good_event_prob hα he₀ (by linarith : 0 < α) hQ hF
  set δ : ℝ := min δ₀ δ_prob
  have hδ_pos : 0 < δ := lt_min hδ₀ hδ_prob
  have hp := hparams δ e₀ hδ_pos (min_le_left _ _) he₀ le_rfl
  obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
    riemann_tail_sum_O_H hα hδ_pos (tail_antitone μ (B 0))
      (fun _ => ENNReal.toReal_nonneg) hF
  -- Compare x^(-α) with H(x) = x * F(x): x^(-α) / H(x) = 1 / (x * ℓ(x)) → 0 since x * ℓ(x) → ∞
  have hpoly_le_H : ∀ᶠ x in atTop, x ^ (-α) ≤ H (tail μ (B 0)) x := by
    have hζ : 0 < (1 : ℝ) / 2 := by norm_num
    obtain ⟨x₀, hx₀, C₁, hC₁, _, _, hpot⟩ :=
      regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hζ
    obtain ⟨x₁, hx₁, hFx₁⟩ := (eventually_ge_atTop x₀ |>.and (regularServiceTail_pos hF)).exists
    have hFx₀_pos : 0 < tail μ (B 0) x₀ := lt_of_lt_of_le hFx₁ (tail_antitone μ (B 0) hx₁)
    -- For x ≥ x₀, F(x) ≥ C₁ * (x/x₀)^(-α - 1/2) * F(x₀), so x * F(x) / x^(-α) ≥ C₁ * F(x₀) * x₀^(α+1/2) * x^(1/2) → ∞
    have hlow : Tendsto (fun x : ℝ => (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2)) * x ^ ((1 : ℝ) / 2))
        atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (by norm_num))
    filter_upwards [eventually_ge_atTop (max x₀ 1), hlow.eventually_ge_atTop 1] with x hx hge1
    have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx_1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hu : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx_x₀
    have h1 := (hpot x₀ le_rfl (x / x₀) hu).1
    rw [div_mul_cancel₀ x hx₀.ne', le_div_iff₀ hFx₀_pos] at h1
    have hdiv : (x / x₀) ^ (-α - 1 / 2) = x ^ (-α - 1 / 2) * x₀ ^ (α + 1 / 2) := by
      rw [Real.div_rpow hx_pos.le hx₀.le, show -α - 1 / 2 = -(α + 1 / 2) by ring,
        Real.rpow_neg hx₀.le, div_inv_eq_mul]
    rw [hdiv] at h1
    have hpow : x * x ^ (-α - 1 / 2) = x ^ (-α) * x ^ ((1 : ℝ) / 2) := by
      have ha : x * x ^ (-α - 1 / 2) = x ^ (1 + (-α - 1 / 2)) := by
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have hb : x ^ (-α) * x ^ ((1 : ℝ) / 2) = x ^ (-α + 1 / 2) := by
        rw [← Real.rpow_add hx_pos]
      rw [ha, hb]; congr 1; ring
    have hHF : H (tail μ (B 0)) x ≥ (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2) * x ^ ((1 : ℝ) / 2)) * x ^ (-α) := by
      unfold H
      calc
        x * tail μ (B 0) x
            ≥ x * (C₁ * (x ^ (-α - 1 / 2) * x₀ ^ (α + 1 / 2)) * tail μ (B 0) x₀) :=
              mul_le_mul_of_nonneg_left h1 hx_pos.le
        _ = (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2)) * (x * x ^ (-α - 1 / 2)) := by ring
        _ = (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2)) * (x ^ (-α) * x ^ ((1 : ℝ) / 2)) := by rw [hpow]
        _ = (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2) * x ^ ((1 : ℝ) / 2)) * x ^ (-α) := by ring
    nlinarith [Real.rpow_nonneg hx_pos.le (-α)]
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 :=
    ae_iff.mp hAB_nn
  refine ⟨C_env + C_tail, by positivity, ?_⟩
  filter_upwards [hev_prob δ hδ_pos (min_le_right _ _), hev_tail, hpoly_le_H,
    eventually_gt_atTop (0 : ℝ)] with x hx_prob hx_tail hx_poly hx_pos
  have hsub :
      {ω | ∃ n : ℕ, c * x < (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).sum} ⊆
      (EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ ∪
      {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} ∪
      (⋃ m : ℕ, {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B (-((m + 1 : ℕ) : ℤ)) ω}) := by
    intro ω ⟨n, hn⟩
    by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
    · by_cases hgood : ω ∈ EnvelopeGoodEvent A B ρ δ e₀ x
      · right
        by_contra hno
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hno
        have hno' : ∀ l : ℕ, 1 ≤ l → l ≤ n → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ)) := by
          intro l hl _
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
          exact hno m
        have hsum_le := fromEmpty_sum_le_of_no_coarse_marks hs hx_pos.le hc.le he₀.le
          hnn.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
          hp.2.2.2.2.2.2 hgood n hno'
        linarith
      · left; left; exact hgood
    · left; right; exact hnn
  have hbig_bound :
      μ (⋃ m : ℕ, {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B (-((m + 1 : ℕ) : ℤ)) ω}) ≤
        ENNReal.ofReal (C_tail * H (tail μ (B 0)) x) := by
    refine (measure_iUnion_le _).trans ?_
    have heq : ∀ m : ℕ,
        μ {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B (-((m + 1 : ℕ) : ℤ)) ω} =
          ENNReal.ofReal (tail μ (B 0) (δ * (x + ((m + 1 : ℕ) : ℝ)))) := by
      intro m
      have h_id : IdentDistrib (B (-((m + 1 : ℕ) : ℤ))) (B 0) μ μ :=
        ⟨(hQ.measurableB _).aemeasurable, (hQ.measurableB 0).aemeasurable, hQ.sameB _⟩
      have hmeas_eq : μ {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B (-((m + 1 : ℕ) : ℤ)) ω} =
          μ {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B 0 ω} :=
        h_id.measure_mem_eq measurableSet_Ioi
      rw [hmeas_eq]
      unfold tail
      exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    simp_rw [heq]
    exact hx_tail
  have hH_nn : 0 ≤ H (tail μ (B 0)) x :=
    mul_nonneg hx_pos.le ENNReal.toReal_nonneg
  calc
    μ _ ≤ μ ((EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ ∪
            {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} ∪
            (⋃ m : ℕ, {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B (-((m + 1 : ℕ) : ℤ)) ω})) :=
          measure_mono hsub
    _ ≤ μ ((EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ ∪
            {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}) +
          μ (⋃ m : ℕ, {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B (-((m + 1 : ℕ) : ℤ)) ω}) :=
          measure_union_le _ _
    _ ≤ (μ (EnvelopeGoodEvent A B ρ δ e₀ x)ᶜ +
          μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}) +
          μ (⋃ m : ℕ, {ω | δ * (x + ((m + 1 : ℕ) : ℝ)) < B (-((m + 1 : ℕ) : ℤ)) ω}) :=
          add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal (C_env * x ^ (-α)) + ENNReal.ofReal (C_tail * H (tail μ (B 0)) x) := by
          rw [hnull, add_zero]
          exact add_le_add hx_prob hbig_bound
    _ ≤ ENNReal.ofReal (C_env * H (tail μ (B 0)) x) + ENNReal.ofReal (C_tail * H (tail μ (B 0)) x) :=
          add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx_poly hC_env.le)) le_rfl
    _ = ENNReal.ofReal ((C_env + C_tail) * H (tail μ (B 0)) x) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC_env.le hH_nn) (mul_nonneg hC_tail.le hH_nn), add_mul]

private lemma tsum_fin_prod_eq_pow (f : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑' t : Fin m → ℕ, ∏ i : Fin m, f (t i) = (∑' k : ℕ, f k) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun t => (t 0, fun j => t j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun t => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by cases p; ext <;> simp }
    rw [← e.symm.tsum_eq]
    have hsplit : ∀ p : ℕ × (Fin m → ℕ),
        ∏ i : Fin (m + 1), f (e.symm p i) = f p.1 * ∏ j : Fin m, f (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hsplit]
    rw [ENNReal.tsum_prod', pow_succ']
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right]

/-- Universal upper bound `waitTail μ s A B (η * x) = O(H(x)^m)` for `m = s - ⌊ρ⌋₊` (`ρ < s`). -/
theorem waitTail_upper_O_H_pow {A B : ℤ → Ω → ℝ} {s : ℕ} {ρ α η : ℝ}
    (hρ : 0 < ρ) (hρs : ρ < (s : ℝ)) (hα : 1 < α) (hη : 0 < η)
    (hQ : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0))) :
    let m := s - ⌊ρ⌋₊
    ∃ C > 0, ∀ᶠ x in atTop,
      waitTail μ s A B (η * x) ≤ C * H (tail μ (B 0)) x ^ m := by
  classical
  intro m
  set r : ℕ := ⌊ρ⌋₊ + 1
  have hr : 0 < r := Nat.succ_pos _
  have hfloor_lt : ⌊ρ⌋₊ < s := (Nat.floor_lt hρ.le).mpr hρs
  have hrs : r ≤ s := hfloor_lt
  have hρr : ρ < (r : ℝ) := by
    dsimp only [r]; push_cast; exact Nat.lt_floor_add_one ρ
  have hm_eq : m = s - r + 1 := by dsimp only [m, r]; omega
  set Q : ℝ := (m : ℝ) * α + 1
  have hQ_pos : 0 < Q := by positivity
  obtain ⟨δ_max, hδ_max, C_env, hC_env, hev_excl⟩ :=
    coarse_marks_exclusion_prob hr hrs hρ hρr hα hη hQ_pos hQ hF
  obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
    riemann_tail_sum_O_H hα hδ_max (tail_antitone μ (B 0))
      (fun _ => ENNReal.toReal_nonneg) hF
  have hindB : iIndepFun B μ := by
    simpa [Function.comp] using hQ.independent.precomp (g := Sum.inr) (fun _ _ h => Sum.inr.inj h)
  have htuple_bound : ∀ x : ℝ, 0 < x →
      μ {ω | ∃ n : ℕ, m ≤ ((Finset.Icc (1 : ℕ) n).filter
          (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card} ≤
        (∑' k : ℕ, ENNReal.ofReal (tail μ (B 0) (δ_max * (x + ((k + 1 : ℕ) : ℝ))))) ^ m := by
    intro x _
    let E : (Fin m → ℕ) → Set Ω := fun t =>
      if Function.Injective t then
        ⋂ i : Fin m, {ω | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω}
      else ∅
    have hsub : {ω | ∃ n : ℕ, m ≤ ((Finset.Icc (1 : ℕ) n).filter
        (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card} ⊆
        ⋃ t : Fin m → ℕ, E t := by
      intro ω ⟨n, hn⟩
      set S := (Finset.Icc (1 : ℕ) n).filter (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hn
      let e : Fin m ≃ T := (Fintype.equivOfCardEq (by simp [hTcard]))
      let t : Fin m → ℕ := fun i => (e i).1 - 1
      have htinj : Function.Injective t := by
        intro i j hij
        have hi_mem : (e i).1 ∈ S := hTS (e i).2
        have hj_mem : (e j).1 ∈ S := hTS (e j).2
        have hi1 : 1 ≤ (e i).1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi_mem).1).1
        have hj1 : 1 ≤ (e j).1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1).1
        have heq : (e i).1 = (e j).1 := by dsimp [t] at hij; omega
        exact e.injective (Subtype.ext heq)
      refine Set.mem_iUnion.mpr ⟨t, ?_⟩
      simp only [E, htinj, ↓reduceIte, Set.mem_iInter, Set.mem_setOf_eq]
      intro i
      have hi_mem : (e i).1 ∈ S := hTS (e i).2
      have hi1 : 1 ≤ (e i).1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi_mem).1).1
      have hti : t i + 1 = (e i).1 := by dsimp [t]; omega
      rw [hti]
      exact (Finset.mem_filter.mp hi_mem).2
    have hmeas_t : ∀ t : Fin m → ℕ,
        μ (E t) ≤ ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ_max * (x + ((t i + 1 : ℕ) : ℝ)))) := by
      intro t
      by_cases hinj : Function.Injective t
      · simp only [E, hinj, ↓reduceIte]
        have hidx_inj : Function.Injective (fun i : Fin m => (-((t i + 1 : ℕ) : ℤ))) := by
          intro i j h
          have h1 : ((t i + 1 : ℕ) : ℤ) = ((t j + 1 : ℕ) : ℤ) := neg_inj.mp h
          exact hinj (Nat.succ.inj (Int.ofNat.inj h1))
        have hind_t : iIndepFun (fun i : Fin m => B (-((t i + 1 : ℕ) : ℤ))) μ :=
          hindB.precomp hidx_inj
        have hind_ind : iIndepFun
            (fun (i : Fin m) (ω : Ω) =>
              Set.indicator {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'}
                (fun _ => (1 : ℝ≥0∞)) ω) μ :=
          hind_t.comp
            (fun i y => Set.indicator (Set.Ioi (δ_max * (x + ((t i + 1 : ℕ) : ℝ)))) (fun _ => (1 : ℝ≥0∞)) y)
            (fun i => measurable_const.indicator measurableSet_Ioi)
        have hprod_ind : ∀ ω,
            (∏ i : Fin m,
              Set.indicator {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'}
                (fun _ => (1 : ℝ≥0∞)) ω) =
            Set.indicator (⋂ i : Fin m, {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'})
              (fun _ => (1 : ℝ≥0∞)) ω := by
          intro ω
          by_cases hmem : ω ∈ ⋂ i : Fin m, {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'}
          · rw [Set.indicator_of_mem hmem]
            rw [Finset.prod_eq_one]
            intro i _
            rw [Set.indicator_of_mem (Set.mem_iInter.mp hmem i)]
          · rw [Set.indicator_of_notMem hmem]
            simp only [Set.mem_iInter, not_forall] at hmem
            obtain ⟨i, hi⟩ := hmem
            exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
        have hmeas_inter : MeasurableSet
            (⋂ i : Fin m, {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'}) :=
          MeasurableSet.iInter fun i => (hQ.measurableB _) measurableSet_Ioi
        have hlhs : μ (⋂ i : Fin m, {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'}) =
            ∫⁻ ω, ∏ i : Fin m,
              Set.indicator {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'}
                (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
          simp_rw [hprod_ind]
          rw [lintegral_indicator_const hmeas_inter, one_mul]
        rw [hlhs, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_ind
          (fun i => measurable_const.indicator ((hQ.measurableB _) measurableSet_Ioi))]
        apply le_of_eq
        refine Finset.prod_congr rfl fun i _ => ?_
        have hmeas_i : MeasurableSet
            {ω' | δ_max * (x + ((t i + 1 : ℕ) : ℝ)) < B (-((t i + 1 : ℕ) : ℤ)) ω'} :=
          (hQ.measurableB _) measurableSet_Ioi
        rw [lintegral_indicator_const hmeas_i, one_mul]
        have h_id : IdentDistrib (B (-((t i + 1 : ℕ) : ℤ))) (B 0) μ μ :=
          ⟨(hQ.measurableB _).aemeasurable, (hQ.measurableB 0).aemeasurable, hQ.sameB _⟩
        have heq := h_id.measure_mem_eq (s := Set.Ioi (δ_max * (x + ((t i + 1 : ℕ) : ℝ)))) measurableSet_Ioi
        change μ (B (-((t i + 1 : ℕ) : ℤ)) ⁻¹' Set.Ioi (δ_max * (x + ((t i + 1 : ℕ) : ℝ)))) = _
        rw [heq]
        unfold tail
        exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      · simp [E, hinj]
    calc
      μ {ω | ∃ n : ℕ, m ≤ ((Finset.Icc (1 : ℕ) n).filter
          (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card}
          ≤ μ (⋃ t : Fin m → ℕ, E t) := measure_mono hsub
      _ ≤ ∑' t : Fin m → ℕ, μ (E t) := measure_iUnion_le _
      _ ≤ ∑' t : Fin m → ℕ,
            ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ_max * (x + ((t i + 1 : ℕ) : ℝ)))) :=
          ENNReal.tsum_le_tsum hmeas_t
      _ = (∑' k : ℕ, ENNReal.ofReal (tail μ (B 0) (δ_max * (x + ((k + 1 : ℕ) : ℝ))))) ^ m :=
          tsum_fin_prod_eq_pow (fun k => ENNReal.ofReal (tail μ (B 0) (δ_max * (x + ((k + 1 : ℕ) : ℝ))))) m
  -- Compare x^(-Q) ≤ H(x)^m eventually
  have hpoly_le_Hm : ∀ᶠ x in atTop, x ^ (-Q) ≤ H (tail μ (B 0)) x ^ m := by
    have hζ : 0 < (1 : ℝ) / (2 * (m : ℝ) + 2) := by positivity
    obtain ⟨x₀, hx₀, C₁, hC₁, _, _, hpot⟩ :=
      regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hζ
    obtain ⟨x₁, hx₁, hFx₁⟩ := (eventually_ge_atTop x₀ |>.and (regularServiceTail_pos hF)).exists
    have hFx₀_pos : 0 < tail μ (B 0) x₀ := lt_of_lt_of_le hFx₁ (tail_antitone μ (B 0) hx₁)
    -- F(x) ≥ c₀ * x^(-α - ζ), so H(x)^m ≥ c₀^m * x^(m*(1 - α - ζ)) = c₀^m * x^(-m*α + m*(1 - ζ))
    -- and x^(-Q) = x^(-m*α - 1), so ratio ≥ c₀^m * x^(m*(1 - ζ) + 1) → ∞!
    set c₀ := C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / (2 * (m : ℝ) + 2))
    have hc₀_pos : 0 < c₀ := by positivity
    set γ : ℝ := (m : ℝ) * (1 - 1 / (2 * (m : ℝ) + 2)) + 1
    have hγ_pos : 0 < γ := by
      have : (0 : ℝ) ≤ (m : ℝ) * (1 - 1 / (2 * (m : ℝ) + 2)) := by
        apply mul_nonneg (Nat.cast_nonneg m)
        have : (1 : ℝ) / (2 * (m : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      dsimp only [γ]; linarith
    have hlow : Tendsto (fun x : ℝ => c₀ ^ m * x ^ γ) atTop atTop :=
      Tendsto.const_mul_atTop (pow_pos hc₀_pos m) (tendsto_rpow_atTop hγ_pos)
    filter_upwards [eventually_ge_atTop (max x₀ 1), hlow.eventually_ge_atTop 1] with x hx hge1
    have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx_1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hu : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx_x₀
    have h1 := (hpot x₀ le_rfl (x / x₀) hu).1
    rw [div_mul_cancel₀ x hx₀.ne', le_div_iff₀ hFx₀_pos] at h1
    have hdiv : (x / x₀) ^ (-α - 1 / (2 * (m : ℝ) + 2)) =
        x ^ (-α - 1 / (2 * (m : ℝ) + 2)) * x₀ ^ (α + 1 / (2 * (m : ℝ) + 2)) := by
      rw [Real.div_rpow hx_pos.le hx₀.le,
        show -α - 1 / (2 * (m : ℝ) + 2) = -(α + 1 / (2 * (m : ℝ) + 2)) by ring,
        Real.rpow_neg hx₀.le, div_inv_eq_mul]
    rw [hdiv] at h1
    have hHx : c₀ * x ^ (1 - α - 1 / (2 * (m : ℝ) + 2)) ≤ H (tail μ (B 0)) x := by
      unfold H
      have hpow : x * x ^ (-α - 1 / (2 * (m : ℝ) + 2)) = x ^ (1 - α - 1 / (2 * (m : ℝ) + 2)) := by
        have ha : x * x ^ (-α - 1 / (2 * (m : ℝ) + 2)) = x ^ (1 + (-α - 1 / (2 * (m : ℝ) + 2))) := by
          rw [Real.rpow_add hx_pos, Real.rpow_one]
        rw [ha]; congr 1; ring
      calc
        c₀ * x ^ (1 - α - 1 / (2 * (m : ℝ) + 2))
            = (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / (2 * (m : ℝ) + 2))) *
                (x * x ^ (-α - 1 / (2 * (m : ℝ) + 2))) := by rw [hpow]
        _ = x * (C₁ * (x ^ (-α - 1 / (2 * (m : ℝ) + 2)) * x₀ ^ (α + 1 / (2 * (m : ℝ) + 2))) *
              tail μ (B 0) x₀) := by ring
        _ ≤ x * tail μ (B 0) x := mul_le_mul_of_nonneg_left h1 hx_pos.le
    have hHm : c₀ ^ m * x ^ ((m : ℝ) * (1 - α - 1 / (2 * (m : ℝ) + 2))) ≤ H (tail μ (B 0)) x ^ m := by
      have hp := pow_le_pow_left₀ (by positivity) hHx m
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le] at hp
      have hexp : (1 - α - 1 / (2 * (m : ℝ) + 2)) * (m : ℝ) = (m : ℝ) * (1 - α - 1 / (2 * (m : ℝ) + 2)) :=
        mul_comm _ _
      rwa [hexp] at hp
    have hexp_eq : x ^ ((m : ℝ) * (1 - α - 1 / (2 * (m : ℝ) + 2))) = x ^ γ * x ^ (-Q) := by
      rw [← Real.rpow_add hx_pos]
      congr 1; dsimp only [γ, Q]; ring
    rw [hexp_eq, ← mul_assoc] at hHm
    calc
      x ^ (-Q) = 1 * x ^ (-Q) := (one_mul _).symm
      _ ≤ (c₀ ^ m * x ^ γ) * x ^ (-Q) :=
            mul_le_mul_of_nonneg_right hge1 (Real.rpow_nonneg hx_pos.le _)
      _ ≤ H (tail μ (B 0)) x ^ m := hHm
  refine ⟨C_env + C_tail ^ m, by positivity, ?_⟩
  filter_upwards [hev_excl δ_max hδ_max le_rfl, hev_tail, hpoly_le_Hm,
    eventually_gt_atTop (0 : ℝ)] with x hx_excl hx_tail hx_poly hx_pos
  have hsub : {ω | ENNReal.ofReal (η * x) < wait s A B ω} ⊆
      ({ω | ENNReal.ofReal (η * x) < wait s A B ω} ∩
        {ω | ∀ n : ℕ, ((Finset.Icc (1 : ℕ) n).filter
          (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card ≤ s - r}) ∪
      {ω | ∃ n : ℕ, m ≤ ((Finset.Icc (1 : ℕ) n).filter
        (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card} := by
    intro ω hω
    by_cases hfew : ∀ n : ℕ, ((Finset.Icc (1 : ℕ) n).filter
        (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card ≤ s - r
    · exact Or.inl ⟨hω, hfew⟩
    · push Not at hfew
      obtain ⟨n, hn⟩ := hfew
      exact Or.inr ⟨n, by omega⟩
  have hH_nn : 0 ≤ H (tail μ (B 0)) x := mul_nonneg hx_pos.le ENNReal.toReal_nonneg
  have hmeas_le : μ {ω | ENNReal.ofReal (η * x) < wait s A B ω} ≤
      ENNReal.ofReal ((C_env + C_tail ^ m) * H (tail μ (B 0)) x ^ m) := by
    calc
      μ {ω | ENNReal.ofReal (η * x) < wait s A B ω}
          ≤ μ ({ω | ENNReal.ofReal (η * x) < wait s A B ω} ∩ _) +
            μ {ω | ∃ n : ℕ, m ≤ ((Finset.Icc (1 : ℕ) n).filter
              (fun l : ℕ => δ_max * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card} :=
            (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (C_env * x ^ (-Q)) +
            (∑' k : ℕ, ENNReal.ofReal (tail μ (B 0) (δ_max * (x + ((k + 1 : ℕ) : ℝ))))) ^ m :=
            add_le_add hx_excl (htuple_bound x hx_pos)
      _ ≤ ENNReal.ofReal (C_env * H (tail μ (B 0)) x ^ m) +
            (ENNReal.ofReal (C_tail * H (tail μ (B 0)) x)) ^ m :=
            add_le_add
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx_poly hC_env.le))
              (pow_le_pow_left' hx_tail m)
      _ = ENNReal.ofReal (C_env * H (tail μ (B 0)) x ^ m) +
            ENNReal.ofReal (C_tail ^ m * H (tail μ (B 0)) x ^ m) := by
            rw [← ENNReal.ofReal_pow (mul_nonneg hC_tail.le hH_nn), mul_pow]
      _ = ENNReal.ofReal ((C_env + C_tail ^ m) * H (tail μ (B 0)) x ^ m) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  unfold waitTail
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

end ProbabilisticConsequences

#print axioms fromEmpty_headD_le_of_few_coarse_marks
#print axioms fromEmpty_sum_le_of_no_coarse_marks
#print axioms coarse_marks_exclusion_prob
#print axioms stationary_sum_tail_O_H
#print axioms waitTail_upper_O_H_pow

end

end FossHalfLoad
