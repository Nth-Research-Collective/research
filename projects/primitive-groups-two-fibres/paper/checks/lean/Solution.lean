import Challenge
import TwoFibresCore

namespace Solution

universe u

theorem answer : Challenge.frozen.{u} := by
  classical
  intro X _ _ G f hp hs ht
  let M := Challenge.Generated G f
  have group_mem (g : G) : (fun x => (g : Equiv.Perm X) x) ∈ M :=
    Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨g, rfl⟩)
  have map_mem : f ∈ M := Submonoid.subset_closure (Set.mem_insert _ _)
  let A : TwoClasses.Action X :=
    { M := {w | (w : Function.End X) ∈ M}
      ident := M.one_mem
      mul := fun hu hv => M.mul_mem hu hv
      trans := fun x y => by
        obtain ⟨g, h⟩ := hp.1 x y
        exact ⟨g, group_mem g, group_mem g⁻¹, h⟩
      primitive := fun r hr stable =>
        hp.2 r hr (fun g x y h => stable g (group_mem g) (group_mem g⁻¹) x y h) }
  have multiple {x y : X} (hne : x ≠ y) (heq : f x = f y) :
      Challenge.HasNonsingletonFibre f (f x) :=
    ⟨x, y, hne, rfl, heq.symm⟩
  obtain ⟨i, j, hne, heq⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
    by_contra! hn
    exact hs (fun _ _ h => Classical.byContradiction (fun ne => hn _ _ ne h))
  let a := f i
  have ha : Challenge.HasNonsingletonFibre f a := multiple hne heq
  obtain ⟨b, cover⟩ : ∃ b, ∀ x y : X, x ≠ y → f x = f y → f x = a ∨ f x = b := by
    by_cases h : ∃ b : X, a ≠ b ∧ Challenge.HasNonsingletonFibre f b
    · obtain ⟨b, hab, hb⟩ := h
      refine ⟨b, ?_⟩
      intro x y ne e
      rcases ht a b (f x) ha hb (multiple ne e) with ab | ax | bx
      · exact (hab ab).elim
      · exact Or.inl ax.symm
      · exact Or.inr bx.symm
    · refine ⟨a, ?_⟩
      intro x y ne e
      exact Or.inl (Classical.byContradiction (fun hxa => h ⟨f x, Ne.symm hxa, multiple ne e⟩))
  obtain ⟨w, hw, equal⟩ := TwoClasses.synchronization A f map_mem hs a b cover
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  exact ⟨w, hw, w x₀, fun x => equal x x₀⟩

end Solution

#print axioms Solution.answer
