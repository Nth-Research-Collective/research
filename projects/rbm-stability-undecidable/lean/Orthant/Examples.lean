import Orthant.Challenge

/-! # Sanity checks for the definitions: each property holds for one example and fails for another -/

namespace Orthant
open Filter Topology
open scoped NNReal

/-- The identity matrix is admissible. -/
example (d : ℕ) : Adm (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨fun i => by simp, fun J _ => ⟨fun _ => 1, fun _ _ => one_pos, fun i hi => by
    simp only [Matrix.one_apply, mul_one, Finset.sum_ite_eq, hi, if_true]; exact one_pos⟩⟩

/-- A matrix with diagonal `1` that is not admissible. -/
example : ¬ Adm (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) := fun h => by
  obtain ⟨x, -, h2⟩ := h.2 Finset.univ Finset.univ_nonempty
  have a := h2 0 (Finset.mem_univ _); have b := h2 1 (Finset.mem_univ _)
  simp [Fin.sum_univ_two] at a b; linarith

/-- With drift `+1` and `R = 1` the path `Z(t) = t` is a fluid path, so the pair is not stable. -/
example : ¬ Stable (fun _ : Fin 1 => (1 : ℝ)) 1 := fun h => by
  have F : Fluid (fun _ : Fin 1 => (1 : ℝ)) 1 0 (fun t _ => (t : ℝ)) 0 :=
    ⟨fun t => by funext i; simp, fun t _ => t.2, continuous_pi fun _ => NNReal.continuous_coe, continuous_const, rfl,
      fun _ _ _ => le_rfl, fun _ _ _ _ _ => rfl⟩
  have h1 := ((continuous_apply (0 : Fin 1)).tendsto _).comp (h _ _ _ F)
  exact not_tendsto_nhds_of_tendsto_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id) _ h1

/-- With drift `-1` and `R = 1` every fluid path tends to `0`. -/
example : Stable (fun _ : Fin 1 => (-1 : ℝ)) 1 := fun z Z Y h => by
  have E : ∀ t, Z t 0 = z 0 - t + Y t 0 := fun t => by
    have := congrFun (h.eq t) 0; simp at this; linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (z 0 + 1).toNNReal] with t ht
  funext i; obtain rfl : i = 0 := Subsingleton.elim _ _
  by_contra hne
  have pos : 0 < Z t 0 := lt_of_le_of_ne (h.nonneg t 0) hne
  -- the last zero before `t`, or `0` if there is none
  have ht' : z 0 + 1 ≤ t := Real.toNNReal_le_iff_le_coe.1 ht
  let S : Set ℝ≥0 := {s | s ≤ t ∧ Z s 0 = 0}
  have y0 : Y 0 0 = 0 := by rw [h.zero]; rfl
  by_cases hS : S.Nonempty
  · have cS : IsClosed S := isClosed_Iic.inter (isClosed_singleton.preimage ((continuous_apply 0).comp h.contZ))
    have bS : BddAbove S := ⟨t, fun s hs => hs.1⟩
    obtain ⟨m1, m2⟩ : sSup S ∈ S := cS.csSup_mem hS bS
    have lt : sSup S < t := lt_of_le_of_ne m1 fun e => pos.ne' (e ▸ m2)
    have c : ∀ u, sSup S < u → u ≤ t → Y t 0 = Y u 0 := fun u h1 h2 => h.flat 0 u t h2 fun v h3 h4 =>
      lt_of_le_of_ne (h.nonneg v 0) fun e => absurd (le_csSup bS ⟨h4, e.symm⟩) (not_le.2 (h1.trans_le h3))
    have lim : Y t 0 = Y (sSup S) 0 := by
      have k1 := ((continuous_apply (0 : Fin 1)).comp h.contY).continuousWithinAt (s := Set.Ioi (sSup S)) (x := sSup S)
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) k1
      filter_upwards [Ioo_mem_nhdsGT lt] with u hu using c u hu.1 hu.2.le
    have e1 := E t; have e2 := E (sSup S)
    rw [m2] at e2
    have : (sSup S : ℝ≥0) < (t : ℝ) := lt
    linarith
  · have : Y t 0 = Y 0 0 := h.flat 0 0 t zero_le fun u _ h2 =>
      lt_of_le_of_ne (h.nonneg u 0) fun e => hS ⟨u, h2, e.symm⟩
    have e1 := E t; rw [this, y0] at e1; linarith

/-- The machine with an empty table is mortal. -/
example : TM.Ok (2, 2, []) ∧ TM.Mortal (2, 2, []) :=
  ⟨⟨le_rfl, le_rfl, fun i q a μ h => by simp [TM.ent] at h⟩, fun c h => by
    obtain ⟨q, a, μ, h, -⟩ := h.2 0; simp [TM.ent] at h⟩

/-- A machine that always moves to the right has an infinite run from the blank tape. -/
example : TM.Ok (2, 2, [some (0, 0, 2)]) ∧ TM.Escapes (2, 2, [some (0, 0, 2)]) := by
  refine ⟨⟨le_rfl, le_rfl, fun i q a μ h => ?_⟩, fun _ => (0, fun _ => 0), ⟨⟨by decide, fun _ => Nat.zero_lt_two⟩, fun n => ?_⟩, by simp⟩
  · cases i with
    | zero => simp [TM.ent] at h; obtain ⟨rfl, rfl, -⟩ := h; decide
    | succ i => simp [TM.ent] at h
  · exact ⟨0, 0, 2, by simp [TM.ent], rfl, fun k => by simp [Function.update_apply]⟩

end Orthant
