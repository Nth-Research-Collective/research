import Orthant.CircuitVal
import Orthant.Turn

/-! # The new memory after a turn, when the token is close to a term of a `0`-run -/

namespace Orthant
open Set
variable {St Br Rg : Type} [Fintype St] [Fintype Br] [Fintype Rg] [DecidableEq St] [DecidableEq Br] [DecidableEq Rg]
  {m : AM ℝ St Br Rg} {A th : ℝ}

namespace Fits
variable (f : Fits m A th)

theorem phi_eq (x : Gate St Br Rg → ℝ) : (m.net A th).phi x = ∑ σ, x (.mem σ .l) := by
  let e : St ↪ Gate St Br Rg := ⟨fun σ => .mem σ .l, fun a b h => by simpa using h⟩
  unfold Net.phi
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun j _ hj => ?_, Finset.sum_map]
  · exact Finset.sum_congr rfl fun σ _ => one_mul _
  · have : (m.net A th).φ j = 0 := by
      change phiG j = 0
      cases j with
      | mem σ y =>
        cases y with
        | l => exact absurd (Finset.mem_map.2 ⟨σ, Finset.mem_univ _, rfl⟩) hj
        | _ => rfl
      | _ => rfl
    rw [this, zero_mul]

include f
variable {L : ℝ} (hL : 0 < L) {x : Gate St Br Rg → ℝ} (hx : ∀ j, 0 ≤ x j) (β : Br) {u : Rg → ℝ} {d : ℝ}
  (hu : ∀ i, m.lo β i ≤ u i ∧ u i ≤ m.hi β i) (hd : (2 * Fintype.card Rg + 1) * d ≤ th) (d0 : 0 ≤ d)
  (h1 : |L - x (.mem (m.src β) .l)| ≤ L / 4) (h2 : ∀ i, |x (.mem (m.src β) (.r i)) - u i * x (.mem (m.src β) .l)| ≤ d * L)
  (h3 : x (.mem (m.src β) .e) ≤ d * L) (h4 : ∀ σ, σ ≠ m.src β → x (.mem σ .l) ≤ L / 4)
include hL hx hu hd d0 h1 h2 h3 h4

theorem U_small : m.U A th L x β ≤ th * L ∧ (m.net A th).val L x (.hat (m.src β) .l) = x (.mem (m.src β) .l) ∧
    ∀ i, (m.net A th).val L x (.hat (m.src β) (.r i)) = x (.mem (m.src β) (.r i)) := by
  have B := fun y => (f.v_bar_hat hL hx (m.src β) y).1
  obtain ⟨g1, g2⟩ := abs_le.1 h1
  have hl : (m.net A th).val L x (.hat (m.src β) .l) = x (.mem (m.src β) .l) := by
    rw [B, min_eq_left (by linarith)]
  have l0 := hx (.mem (m.src β) .l)
  have d1 : d * L ≤ L := by
    have : d ≤ 1 := by
      have : (0 : ℝ) ≤ Fintype.card Rg * d := by positivity
      linarith [f.th1]
    exact mul_le_of_le_one_left hL.le this
  have hr : ∀ i, (m.net A th).val L x (.hat (m.src β) (.r i)) = x (.mem (m.src β) (.r i)) := fun i => by
    rw [B, min_eq_left]
    have := (abs_le.1 (h2 i)).2
    have : u i * x (.mem (m.src β) .l) ≤ x (.mem (m.src β) .l) := mul_le_of_le_one_left l0 ((hu i).2.trans (f.hi1 β i))
    linarith
  refine ⟨?_, hl, hr⟩
  obtain ⟨H, -⟩ := f.v_branch hL hx β _ _ _ rfl rfl fun i => rfl
  rw [H, hl]
  simp only [hr]
  have e0 : (m.net A th).val L x (.hat (m.src β) .e) ≤ d * L := by rw [B]; exact (min_le_left _ _).trans h3
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  have : ∑ i, (max 0 (m.lo β i * x (.mem (m.src β) .l) - x (.mem (m.src β) (.r i)))
      + max 0 (x (.mem (m.src β) (.r i)) - m.hi β i * x (.mem (m.src β) .l))) ≤ ∑ _i : Rg, 2 * (d * L) :=
    Finset.sum_le_sum fun i _ => by
      have a1 := abs_le.1 (h2 i)
      have a2 := mul_le_mul_of_nonneg_right (hu i).1 l0
      have a3 := mul_le_mul_of_nonneg_right (hu i).2 l0
      have : 0 ≤ d * L := by positivity
      have b1 : max 0 (m.lo β i * x (.mem (m.src β) .l) - x (.mem (m.src β) (.r i))) ≤ d * L := max_le this (by linarith)
      have b2 : max 0 (x (.mem (m.src β) (.r i)) - m.hi β i * x (.mem (m.src β) .l)) ≤ d * L := max_le this (by linarith)
      linarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have := mul_le_mul_of_nonneg_right hd hL.le
  linarith

/-- The memory after an exact turn. -/
theorem F_run (σ : St) : (m.net A th).F L x (.mem σ .l) = (if m.tgt β = σ then A * x (.mem (m.src β) .l) else 0) ∧
    (∀ i, (m.net A th).F L x (.mem σ (.r i)) =
      if m.tgt β = σ then A * max 0 (m.a β i * x (.mem (m.src β) (.r i)) + m.c β i * x (.mem (m.src β) .l)) else 0) ∧
    (m.net A th).F L x (.mem σ .e) = 0 := by
  obtain ⟨U1, hl, hr⟩ := f.U_small hL hx β hu hd d0 h1 h2 h3 h4
  have t0 := mul_pos f.th0 hL
  obtain ⟨o1, o2, o3⟩ := f.out_a hL hx β (by linarith)
  have zero : ∀ β', β' ≠ β → ∀ y, (m.net A th).val L x (.o β' y) = 0 := fun β' hne y => by
    refine f.out_b hL hx β' ?_ y
    by_cases hs : m.src β' = m.src β
    · by_contra hcon
      exact hne (f.out_d hL hx β' β hs (not_le.1 hcon) (by linarith))
    · have b1 := (f.v_bar_hat hL hx (m.src β') .l).1
      have b2 := (f.U_parts hL hx β' _ _ _ rfl rfl fun i => rfl).2.1
      have b3 : (m.net A th).val L x (.hat (m.src β') .l) ≤ L / 4 := by rw [b1]; exact (min_le_left _ _).trans (h4 _ hs)
      have := mul_le_mul_of_nonneg_right f.th1 hL.le
      linarith
  have key : ∀ y, (m.net A th).F L x (.mem σ y) = if m.tgt β = σ then (m.net A th).val L x (.o β y) else 0 := fun y => by
    rw [f.F_mem hL hx, Finset.sum_eq_single β (fun β' _ h => by rw [zero β' h, ite_self]) (fun h => absurd (Finset.mem_univ _) h)]
    split_ifs
    · exact min_eq_right (f.out_e hL hx β y).2
    · exact min_eq_right (mul_nonneg (f.cc0 y).le hL.le)
  refine ⟨by rw [key, o1, hl], fun i => by rw [key, o2, hl, hr], ?_⟩
  rw [key, o3, max_eq_left (by linarith), mul_zero, ite_self]

end Fits
end Orthant
