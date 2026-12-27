import C01.Stage
set_option linter.all false

/-! # Bisection of the gaps -/

open Filter Topology Set
open scoped unitInterval NNReal

noncomputable section

namespace C01

lemma stage_zero (F : Set I) (y : ℕ → I) : stage F y 0 = F := by
  ext x; constructor
  · rintro (h | ⟨k, h1, h2, -⟩)
    · exact h
    · omega
  · exact Or.inl

lemma stage_succ (F : Set I) (y : ℕ → I) (m : ℕ) : stage F y (m + 1) = insert (y (m + 1)) (stage F y m) := by
  ext x; constructor
  · rintro (h | ⟨k, h1, h2, rfl⟩)
    · exact Or.inr (Or.inl h)
    · rcases Nat.lt_or_ge m k with h | h
      · rw [show k = m + 1 by omega]; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨k, h1, h, rfl⟩)
  · rintro (rfl | h | ⟨k, h1, h2, rfl⟩)
    · exact Or.inr ⟨m + 1, by omega, le_rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, h1, by omega, rfl⟩

lemma stage_mono (F : Set I) (y : ℕ → I) {m n : ℕ} (h : m ≤ n) : stage F y m ⊆ stage F y n := by
  rintro x (hx | ⟨k, h1, h2, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨k, h1, h2.trans h, rfl⟩

/-- Each point is in `K` or in a gap of `K`. -/
def Filled (K : Set I) : Prop := ∀ x, x ∈ K ∨ ∃ a b, IsGap K a b ∧ a < x ∧ x < b

lemma Filled.step {K : Set I} (hK : Filled K) {l r y : I} (hg : IsGap K l r) (hy : (y : ℝ) = ((l : ℝ) + r) / 2) :
    Filled (insert y K) := by
  intro x
  rcases hK x with h | ⟨a, b, hab, h1, h2⟩
  · exact Or.inl (Or.inr h)
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · by_cases hlx : l < x
    · exact Or.inr ⟨l, y, gap_left hg hy, hlx, hxy⟩
    · refine Or.inr ⟨a, b, ⟨Or.inr hab.1, Or.inr hab.2.1, hab.2.2.1, ?_⟩, h1, h2⟩
      rintro z (rfl | hz) h3
      · exact hab.2.2.2 l hg.1 ⟨h1.trans_le (not_lt.1 hlx), (l_lt_mid hg.2.2.1 hy).trans h3.2⟩ |>.elim
      · exact hab.2.2.2 z hz h3
  · exact Or.inl (Or.inl rfl)
  · by_cases hxr : x < r
    · exact Or.inr ⟨y, r, gap_right hg hy, hxy, hxr⟩
    · refine Or.inr ⟨a, b, ⟨Or.inr hab.1, Or.inr hab.2.1, hab.2.2.1, ?_⟩, h1, h2⟩
      rintro z (rfl | hz) h3
      · exact hab.2.2.2 r hg.2.1 ⟨h3.1.trans (mid_lt_r hg.2.2.1 hy), (not_lt.1 hxr).trans_lt h2⟩ |>.elim
      · exact hab.2.2.2 z hz h3

lemma IEmb.filled {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (e : IEmb Y) : Filled (range e) := by
  intro x
  by_cases hx : x ∈ range e
  · exact Or.inl hx
  have h1 : e (e.l x) < x := lt_of_le_of_ne (e.l_le x) fun h => hx ⟨_, h⟩
  have h2 : x < e (e.r x) := lt_of_le_of_ne (e.le_r x) fun h => hx ⟨_, h.symm⟩
  refine Or.inr ⟨_, _, ⟨⟨_, rfl⟩, ⟨_, rfl⟩, h1.trans h2, ?_⟩, h1, h2⟩
  rintro _ ⟨z, rfl⟩ ⟨h3, h4⟩
  rcases le_total (e z) x with h | h
  · exact absurd (e.le_l h) (not_le.2 h3)
  · exact absurd (e.r_le h) (not_le.2 h4)

section Bisection

variable {ι : Omega → I} {y l r : ℕ → I} (hB : IsBisection ι y l r)
include hB

/-- The embedding of a bisection. -/
def IsBisection.emb : IEmb Omega := ⟨ι, hB.continuous, hB.injective, hB.zero_mem, hB.one_mem⟩

lemma IsBisection.gap' (m : ℕ) : IsGap (stage (range ι) y m) (l (m + 1)) (r (m + 1)) := hB.gap (m + 1) (by omega)
lemma IsBisection.mid' (m : ℕ) : (y (m + 1) : ℝ) = ((l (m + 1) : ℝ) + r (m + 1)) / 2 := hB.midpoint (m + 1) (by omega)

lemma IsBisection.filled (m : ℕ) : Filled (stage (range ι) y m) := by
  induction m with
  | zero => rw [stage_zero]; exact hB.emb.filled
  | succ m ih => rw [stage_succ]; exact ih.step (hB.gap' m) (hB.mid' m)

/-- The gap around a point is halved again and again. -/
lemma IsBisection.halving (x : I) (j : ℕ) : ∃ n, x ∈ stage (range ι) y n ∨
    ∃ a b, IsGap (stage (range ι) y n) a b ∧ a < x ∧ x < b ∧ (b : ℝ) - a ≤ (1 / 2) ^ j := by
  induction j with
  | zero =>
    refine ⟨0, (hB.filled 0 x).imp id ?_⟩
    rintro ⟨a, b, h, h1, h2⟩
    exact ⟨a, b, h, h1, h2, by have := a.2.1; have := b.2.2; simp; linarith⟩
  | succ j ih =>
    obtain ⟨n, h | ⟨a, b, hab, h1, h2, h3⟩⟩ := ih
    · exact ⟨n, Or.inl h⟩
    obtain ⟨k, hk, rfl, rfl⟩ := hB.exhaustive n a b hab
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨m + 1, ?_⟩
    have hy := hB.mid' m
    rw [stage_succ]
    rcases lt_trichotomy x (y (m + 1)) with h | rfl | h
    · exact Or.inr ⟨_, _, gap_left (hB.gap' m) hy, h1, h, by rw [hy, pow_succ]; linarith⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨_, _, gap_right (hB.gap' m) hy, h, h2, by rw [hy, pow_succ]; linarith⟩

/-- The stages become dense, uniformly. -/
lemma IsBisection.exists_net {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ z : I, ∃ p ∈ stage (range ι) y n, |(p : ℝ) - z| < ε := by
  let U : ℕ → Set I := fun n => ⋃ p ∈ stage (range ι) y n, {z : I | |(p : ℝ) - z| < ε}
  have hU : ∀ n, IsOpen (U n) := fun n => isOpen_biUnion fun p _ => isOpen_lt (by fun_prop) continuous_const
  have hm : Monotone U := fun m n h => biUnion_subset_biUnion_left (stage_mono _ _ h)
  have hc : (univ : Set I) ⊆ ⋃ n, U n := fun z _ => by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨n, h | ⟨a, b, hab, h1, h2, h3⟩⟩ := hB.halving z j
    · exact mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨z, h, by simpa using hε⟩⟩
    · refine mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨a, hab.1, ?_⟩⟩
      have h1' : (a : ℝ) < z := h1
      have h2' : (z : ℝ) < b := h2
      change |(a : ℝ) - z| < ε
      rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U hU hc (hm.directed_le)
  refine ⟨N, fun n hn z => ?_⟩
  obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 (hm hn (hN (mem_univ z)))
  exact ⟨p, hp, h⟩

lemma IsBisection.exists_mesh {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ a b, IsGap (stage (range ι) y n) a b → (b : ℝ) - a < ε := by
  obtain ⟨N, hN⟩ := hB.exists_net (show 0 < ε / 2 by positivity)
  refine ⟨N, fun n hn a b hab => ?_⟩
  have h : (a : ℝ) < b := hab.2.2.1
  let z : I := ⟨((a : ℝ) + b) / 2, by have := a.2.1; have := b.2.2; have := a.2.2; have := b.2.1; constructor <;> linarith⟩
  have hz : (z : ℝ) = ((a : ℝ) + b) / 2 := rfl
  obtain ⟨p, hp, h1⟩ := hN n hn z
  by_contra h2
  rw [abs_lt, hz] at h1
  refine hab.2.2.2 p hp ⟨?_, ?_⟩
  · rw [← Subtype.coe_lt_coe]; linarith [h1.1]
  · rw [← Subtype.coe_lt_coe]; linarith [h1.2]

end Bisection

end C01
