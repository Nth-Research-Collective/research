import LeeYang.PNSpace
import LeeYang.GraceThm

/-! Lemma 2.5 in the form of the paper. -/

open MvPolynomial Finset Module Challenge

namespace LeeYang

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

variable {m N : ℕ}

/-- The degree of the eigenvectors is at most `N`. -/
theorem decomp_le (h0 : 0 < N) {P : PolyS m} (hP : P.IsHomogeneous N) :
    ∃ (c : ℂ) (a : Fin (m + 2) → ℂ), ∃ Z ∈ High m N (N + 1), P = c • X none ^ N + linP m N a + Z := by
  classical
  have hd : ∀ d : Option (Fin (m + 2)) →₀ ℕ, Finsupp.weight 1 d = N → Finsupp.weight (xw m) d ≤ N := by
    intro d hd
    rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply]
    refine Finsupp.sum_le_sum fun o _ => ?_
    cases o <;> simp [xw]
  choose! c a Z hZ h using fun d (hd1 : d ∈ P.support) =>
    decomp_xhom (m := m) h0 (Finsupp.weight (xw m) d) (monomial d (coeff d P))
      (isWeightedHomogeneous_monomial _ _ _ rfl)
      (isWeightedHomogeneous_monomial _ _ _ (hP (mem_support_iff.1 hd1)))
  refine ⟨∑ d ∈ P.support, c d, ∑ d ∈ P.support, a d, ∑ d ∈ P.support, Z d,
    Submodule.sum_mem _ fun d h1 => high_mono (Nat.succ_le_succ (hd d (hP (mem_support_iff.1 h1)))) (hZ d h1), ?_⟩
  have hl : linP m N (∑ d ∈ P.support, a d) = ∑ d ∈ P.support, linP m N (a d) := by
    simp only [linP, Finset.sum_apply, map_sum, sum_mul, mul_sum]
    exact sum_comm
  conv_lhs => rw [P.as_sum]
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, hl, sum_smul]

theorem high_sum {Z : PolyS m} (hZ : Z ∈ High m N (N + 1)) :
    ∃ W : ℕ → PolyS m, Z = ∑ l ∈ Icc 2 N, W l ∧ ∀ l ∈ Icc 2 N, W l ∈ Eig m N l := by
  classical
  refine Submodule.iSup_induction (fun l : {l : ℕ // 2 ≤ l ∧ l < N + 1} => Eig m N l)
    (motive := fun Z => ∃ W : ℕ → PolyS m, Z = ∑ l ∈ Icc 2 N, W l ∧ ∀ l ∈ Icc 2 N, W l ∈ Eig m N l) hZ ?_ ?_ ?_
  · rintro ⟨l, h2, h3⟩ z hz
    have hl : l ∈ Icc 2 N := mem_Icc.2 ⟨h2, by omega⟩
    refine ⟨Pi.single l z, by simp [Pi.single_apply, hl], fun l' _ => ?_⟩
    rcases eq_or_ne l' l with rfl | h
    · simpa using hz
    · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _
  · exact ⟨0, by simp, fun l _ => Submodule.zero_mem _⟩
  · rintro z z' ⟨W, h, hW⟩ ⟨W', h', hW'⟩
    exact ⟨W + W', by rw [h, h', ← sum_add_distrib]; rfl, fun l hl => Submodule.add_mem _ (hW l hl) (hW' l hl)⟩

theorem lem_2_5 : Lem_2_5 := by
  intro m N
  refine ⟨⟨fun P _ h => lap_cone h, exists_isLap m N⟩, fun hN => ⟨lap_X0 N, fun a => ?_, fun P hP => ⟨?_, ?_⟩⟩⟩
  · have h := lap_linP (m := m) N a
    rw [show ev m 1 = (m + 1 : ℂ) by simp [ev]; ring] at h
    exact h
  · obtain ⟨c, a, Z, hZ, h⟩ := decomp_le hN hP
    obtain ⟨W, h1, hW⟩ := high_sum hZ
    exact ⟨c, a, W, by rw [h, h1, smul_eq_C_mul]; rfl, fun l hl => mem_Eig.1 (hW l hl)⟩
  · rintro c a W ⟨h, hW⟩
    have h1 : mean m P = c := by
      rw [h, map_add, map_add, map_sum, sum_eq_zero fun l hl => mean_eig (N := N) (l := l)
        (by have := (mem_Icc.1 hl).1; omega) (mem_Eig.2 (hW l hl)), ← smul_eq_C_mul, map_smul, mean_X0,
        show mean m (X none ^ (N - 1) * ∑ j, C (a j) * X (some j)) = 0 from mean_linP hN a]
      simp
    exact h1

end LeeYang
