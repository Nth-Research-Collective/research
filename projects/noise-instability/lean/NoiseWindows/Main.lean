import NoiseWindows.Solve
import NoiseWindows.Exclusive

/-! # The two theorems -/

noncomputable section

namespace NoiseWindows

/-- **Theorem 2**, from the outside theorems. -/
theorem undecidable_of (O : OutsideTheorems) : Statement.undecidable := by
  obtain ⟨ι, _, _, b₀, b₁, h1, h1', h2, h3⟩ := windows_of O haltSet haltSet_re
  have s₀ := continuous_field b₀
  have s₁ := continuous_field b₁
  have hw : ∀ n : ℕ, (n + 1 ∉ haltSet → ExpErgodic (field b₀) (1 / (n + 1)) ∧
      ExpErgodic (field b₁) (1 / (n + 1))) ∧ (n + 1 ∈ haltSet →
      Escapes (field b₀) (1 / (n + 1)) ∧ MayExplode (field b₁) (1 / (n + 1))) := by
    intro n
    have := h3 (n + 1) (1 / (n + 1)) (by omega) (by
      push_cast; rw [sub_self, abs_zero]; positivity)
    exact this
  have x₀ : ∀ n : ℕ, ExpErgodic (field b₀) (1 / (n + 1)) → ¬ Escapes (field b₀) (1 / (n + 1)) :=
    fun n => not_escapes O.wellPosed s₀
  have x₁ : ∀ n : ℕ, ExpErgodic (field b₁) (1 / (n + 1)) → ¬ MayExplode (field b₁) (1 / (n + 1)) :=
    fun n => not_explodes O.wellPosed s₁
  have e₀ : ∀ n : ℕ, ExpErgodic (field b₀) (1 / (n + 1)) ↔ n + 1 ∉ haltSet := fun n =>
    ⟨fun h hn => x₀ n h ((hw n).2 hn).1, fun hn => ((hw n).1 hn).1⟩
  have f₀ : ∀ n : ℕ, Escapes (field b₀) (1 / (n + 1)) ↔ n + 1 ∈ haltSet := fun n =>
    ⟨fun h => by by_contra hn; exact x₀ n ((hw n).1 hn).1 h, fun hn => ((hw n).2 hn).1⟩
  have e₁ : ∀ n : ℕ, ExpErgodic (field b₁) (1 / (n + 1)) ↔ n + 1 ∉ haltSet := fun n =>
    ⟨fun h hn => x₁ n h ((hw n).2 hn).2, fun hn => ((hw n).1 hn).2⟩
  have f₁ : ∀ n : ℕ, MayExplode (field b₁) (1 / (n + 1)) ↔ n + 1 ∈ haltSet := fun n =>
    ⟨fun h => by by_contra hn; exact x₁ n ((hw n).1 hn).2 h, fun hn => ((hw n).2 hn).2⟩
  refine ⟨ι, inferInstance, inferInstance, b₀, b₁, h1, h1', h2, fun n => ?_, fun n => ?_, not_computable_of_iff_not e₀,
    not_computable_of_iff f₀, not_computable_of_iff_not e₁, not_computable_of_iff f₁⟩
  · rw [e₀, f₀]; by_cases h : n + 1 ∈ haltSet <;> simp [Xor', h]
  · rw [e₁, f₁]; by_cases h : n + 1 ∈ haltSet <;> simp [Xor', h]

/-- Both theorems. -/
theorem main (O : OutsideTheorems) : Statement.windows ∧ Statement.undecidable :=
  ⟨windows_of O, undecidable_of O⟩

end NoiseWindows
