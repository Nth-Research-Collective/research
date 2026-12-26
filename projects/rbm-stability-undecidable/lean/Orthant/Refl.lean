import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Reflection in one coordinate (Section 2.1 of the paper) -/

namespace Orthant
open Set

/-- One reflected coordinate `x` with input `ξ` and regulator `y`, on `[0, ∞)`. -/
structure Refl (x ξ y : ℝ → ℝ) : Prop where
  eq : ∀ s t, 0 ≤ s → s ≤ t → x t = x s + (ξ t - ξ s) + (y t - y s)
  nonneg : ∀ t, 0 ≤ t → 0 ≤ x t
  contx : ContinuousOn x (Ici 0)
  conty : ContinuousOn y (Ici 0)
  mono : ∀ s t, 0 ≤ s → s ≤ t → y s ≤ y t
  flat : ∀ s t, 0 ≤ s → s ≤ t → (∀ u ∈ Icc s t, 0 < x u) → y t = y s

namespace Refl
variable {x ξ y : ℝ → ℝ} (h : Refl x ξ y) {s t M : ℝ}
include h

/-- If the regulator grows on `[s,t]`, there is a time `u` with `x u = 0` after which it is constant. -/
theorem last_push (hs : 0 ≤ s) (hst : s ≤ t) (hy : y s < y t) :
    ∃ u ∈ Icc s t, x u = 0 ∧ y u = y t := by
  have hcy : ContinuousOn y (Icc s t) := h.conty.mono fun u hu => hs.trans hu.1
  have hcx : ContinuousOn x (Icc s t) := h.contx.mono fun u hu => hs.trans hu.1
  let S : Set ℝ := Icc s t ∩ y ⁻¹' {y t}
  have hSc : IsClosed S := hcy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty := ⟨t, ⟨hst, le_rfl⟩, rfl⟩
  have hSb : BddBelow S := ⟨s, fun u hu => hu.1.1⟩
  have hu : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set u := sInf S with hudef
  obtain ⟨huI, huy⟩ := hu
  have huy : y u = y t := huy
  refine ⟨u, huI, ?_, huy⟩
  by_contra hne
  have hpos : 0 < x u := lt_of_le_of_ne (h.nonneg u (hs.trans huI.1)) (Ne.symm hne)
  have hsu : s < u := lt_of_le_of_ne huI.1 (by rintro e; rw [e] at hy; exact absurd huy hy.ne)
  have hev : ∀ᶠ v in nhdsWithin u (Icc s t), 0 < x v := (hcx u huI).eventually (lt_mem_nhds hpos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  let r := max s (u - ε / 2)
  have hr1 : s ≤ r := le_max_left _ _
  have hru : r < u := max_lt hsu (by linarith)
  have hflat := h.flat r u (hs.trans hr1) hru.le (fun v hv => hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : u - ε / 2 ≤ r := le_max_right _ _
      constructor <;> linarith [hv.1, hv.2], hr1.trans hv.1, hv.2.trans huI.2⟩)
  have : r ∈ S := ⟨⟨hr1, hru.le.trans huI.2⟩, by show y r = y t; rw [← hflat, huy]⟩
  exact absurd (csInf_le hSb this) (not_le.2 hru)

/-- Upper bound for the regulator, first formula of Lemma 2.1. -/
theorem push_le (hs : 0 ≤ s) (hst : s ≤ t) (hM : 0 ≤ M)
    (hb : ∀ u ∈ Icc s t, x u = 0 → - x s - (ξ u - ξ s) ≤ M) : y t - y s ≤ M := by
  rcases (h.mono s t hs hst).eq_or_lt with e | hlt
  · linarith
  · obtain ⟨u, hu, hx, hy⟩ := h.last_push hs hst hlt
    have := h.eq s u hs hu.1
    linarith [hb u hu hx]

/-- Lower bound for the regulator, first formula of Lemma 2.1. -/
theorem le_push (hs : 0 ≤ s) {u : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    - x s - (ξ u - ξ s) ≤ y t - y s := by
  have := h.eq s u hs hsu
  linarith [h.nonneg u (hs.trans hsu), h.mono u t (hs.trans hsu) hut]

/-- Upper bound for the coordinate, second formula of Lemma 2.1. -/
theorem val_le (hs : 0 ≤ s) (hst : s ≤ t) (h1 : x s + (ξ t - ξ s) ≤ M)
    (hb : ∀ u ∈ Icc s t, x u = 0 → ξ t - ξ u ≤ M) : x t ≤ M := by
  rcases (h.mono s t hs hst).eq_or_lt with e | hlt
  · linarith [h.eq s t hs hst]
  · obtain ⟨u, hu, hx, hy⟩ := h.last_push hs hst hlt
    linarith [h.eq u t (hs.trans hu.1) hu.2, hb u hu hx]

/-- A coordinate that starts at `0` and whose input falls stays at `0`. -/
theorem zero_of_anti (hs : 0 ≤ s) (hst : s ≤ t) (h0 : x s = 0)
    (hb : ∀ u ∈ Icc s t, ξ t ≤ ξ u) : x t = 0 :=
  le_antisymm (h.val_le hs hst (by linarith [hb s ⟨le_rfl, hst⟩])
    fun u hu _ => by linarith [hb u hu]) (h.nonneg t (hs.trans hst))

/-- The regulator is constant while the input does not fall. -/
theorem push_eq_zero (hs : 0 ≤ s) (hst : s ≤ t) (hb : ∀ u ∈ Icc s t, ξ s ≤ ξ u) : y t = y s :=
  have := h.push_le hs hst le_rfl fun u hu _ => by linarith [hb u hu, h.nonneg s hs]
  le_antisymm (by linarith) (h.mono s t hs hst)

end Refl

/-- First zero of a continuous nonnegative function after `s`, if there is a zero. -/
theorem first_zero {x : ℝ → ℝ} (hc : ContinuousOn x (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ x t) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : x t = 0) :
    ∃ u ∈ Icc s t, x u = 0 ∧ ∀ v, s ≤ v → v < u → 0 < x v := by
  let S : Set ℝ := Icc s t ∩ x ⁻¹' {0}
  have hSc : IsClosed S := (hc.mono fun u hu => hs.trans hu.1).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton
  have hSb : BddBelow S := ⟨s, fun u hu => hu.1.1⟩
  have hu : sInf S ∈ S := hSc.csInf_mem ⟨t, ⟨hst, le_rfl⟩, ht⟩ hSb
  refine ⟨sInf S, hu.1, hu.2, fun v hsv hv => lt_of_le_of_ne (hn v (hs.trans hsv)) fun e => ?_⟩
  exact absurd (csInf_le hSb ⟨⟨hsv, hv.le.trans hu.1.2⟩, e.symm⟩) (not_le.2 hv)

end Orthant
