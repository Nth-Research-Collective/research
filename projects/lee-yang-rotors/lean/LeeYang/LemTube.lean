import LeeYang.Challenge
import LeeYang.LieBall
import LeeYang.Phi4

/-! Lemmas 2.1, 2.2 and 2.3 in the form of the paper. -/

open Finset

namespace LeeYang

variable {m : ℕ}

theorem mem_Kset {g : Fin (m + 2) → ℂ} (hg : g ∈ Challenge.Kset m) :
    ∃ v : Fin (m + 1) → ℝ, ∑ i, v i ^ 2 ≤ 1 ∧ ∀ s, Challenge.dot g s = s 0 + ∑ i, Complex.I * v i * s i.succ := by
  obtain ⟨v, hv, rfl⟩ := hg
  exact ⟨v, by simpa using hv, fun s => by simp [Challenge.dot, Fin.sum_univ_succ]⟩

theorem actT_image {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : R.transpose * R = 1) :
    Challenge.rotT R '' Challenge.Omega m = Challenge.Omega m := by
  have h2 : ∀ (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), R.transpose * R = 1 →
      ∀ h ∈ Challenge.Omega m, Challenge.rotT R h ∈ Challenge.Omega m := fun R hR h hh => actT_Omega hR hh
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun h hh => h2 R hR h hh) fun h hh => ?_
  have hR' : R * R.transpose = 1 := mul_eq_one_comm.1 hR
  refine ⟨Challenge.rotT R.transpose h, h2 _ (by rwa [Matrix.transpose_transpose]) h hh, ?_⟩
  funext k
  refine Fin.cases rfl (fun i => ?_) k
  have h3 : ∀ l, ∑ j, (R i j : ℂ) * (R l j : ℂ) = if i = l then 1 else 0 := by
    intro l
    have := congrFun (congrFun hR' i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply] at this
    have h4 := congrArg (fun t : ℝ => (t : ℂ)) this
    push_cast at h4
    rw [h4]; split_ifs <;> simp
  simp only [Challenge.rotT, Fin.cons_succ, Matrix.transpose_apply, mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, h3, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem lem_2_1 : Challenge.Lem_2_1 := by
  intro m
  refine ⟨⟨isOpen_Omega, convex_Omega, fun h hh c hc => ?_, fun R hR => actT_image hR⟩, fun h hh g hg => ?_,
    fun h hh => ?_, fun h hh => ?_⟩
  · have := Omega_smul (m := m) hh hc
    rwa [show c • h = (c : ℂ) • h from funext fun j => by simp]
  · obtain ⟨v, hv, h1⟩ := mem_Kset hg
    rw [h1]; exact Omega_pair hh v hv
  · rintro ⟨r, hr, h1⟩
    have h2 := Omega_sq (m := m) hh
    rw [show ∑ j, h j ^ 2 = (r : ℂ) by rw [← h1]; exact sum_congr rfl fun j _ => pow_two (h j)] at h2
    exact absurd (Complex.ofReal_mem_slitPlane.1 h2) hr.not_gt
  · obtain ⟨ζ, v, hζ, hv, h1⟩ := tube_decomp (m := m) hh
    let e := (Fintype.equivFin (DIdx m)).symm
    refine ⟨_, fun k => ζ (e k), fun k => Fin.cons 1 fun i => Complex.I * v (e k) i,
      fun k => ⟨v (e k), by simpa using hv (e k), rfl⟩, fun k => hζ _, funext fun p => ?_⟩
    have h2 := h1 (Pi.single p 1)
    have h3 : ∀ w : Fin (m + 1) → ℝ, gform w (Pi.single p 1) =
        (Fin.cons 1 fun i => Complex.I * w i : Fin (m + 2) → ℂ) p := by
      intro w
      have : gform w (Pi.single p 1) = ∑ j, (Fin.cons 1 fun i => Complex.I * w i : Fin (m + 2) → ℂ) j *
          (Pi.single p 1 : Fin (m + 2) → ℂ) j := by rw [Fin.sum_univ_succ]; simp [gform]
      rw [this]; simp [Pi.single_apply]
    rw [show dot h (Pi.single p 1) = h p by simp [dot, Pi.single_apply]] at h2
    rw [h2, Finset.sum_apply, ← e.sum_comp]
    exact sum_congr rfl fun k _ => by rw [h3]; rfl

theorem mem_Dom {s : Fin (m + 2) → ℂ} : s ∈ Challenge.Dom m ↔ ∑ j, s j ^ 2 = 1 ∧ s ∈ Omega m := by
  rw [show ∑ j, s j ^ 2 = Challenge.dot s s from sum_congr rfl fun j _ => pow_two (s j)]; rfl

theorem lem_2_2 : Challenge.Lem_2_2 := by
  intro m s hs s' hs'
  obtain ⟨h1, h2⟩ := mem_Dom.1 hs
  obtain ⟨h1', h2'⟩ := mem_Dom.1 hs'
  refine ⟨fun ε h0 hε => ?_, fun ζ hζ g hg => ?_⟩
  · have h := factor_pair (R := 1) (by simp) h2 h2' h1 h1' h0 hε
    have e : actT 1 s' = s' := by
      funext k
      refine Fin.cases rfl (fun i => ?_) k
      rw [actT_succ, sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne hj.symm]) (by simp)]; simp
    rwa [e] at h
  · obtain ⟨v, hv, h3⟩ := mem_Kset hg
    rw [h3]; exact factor_field (Omega_pair h2 v hv) hζ

theorem differentiableOn_quot {n : ℕ} {c d : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ℂ)}
    (hc : DifferentiableOn ℂ c S) (hd : DifferentiableOn ℂ d S) (h : ∀ x ∈ S, d x ≠ 0) :
    DifferentiableOn ℂ (fun x => c x / d x) S := by
  simp only [div_eq_mul_inv]; exact hc.mul (hd.inv h)

theorem lem_2_3 : Challenge.Lem_2_3 := by
  intro m
  have hX : ∀ q : Fin (m + 1) → ℂ, Challenge.lieNorm q < 1 → Challenge.Xq q none ≠ 0 :=
    fun q hq => ball_X0 ((lieNorm_lt_one_iff q).1 hq)
  obtain ⟨h1, h2⟩ := lie_ball_tube (m := m)
  refine ⟨⟨hX, ⟨fun q hq => mem_Dom.2 ⟨(h1 q hq).2.1, (h1 q hq).1⟩, fun q hq q' hq' h => ?_, fun s hs => ?_⟩, ?_,
    fun s hs => (h2 s (mem_Dom.1 hs).2 (mem_Dom.1 hs).1).1, ?_, fun q hq => funext (h1 q hq).2.2⟩,
    lie_sphere_boundary⟩
  · funext i
    rw [← (h1 q hq).2.2 i, ← (h1 q' hq').2.2 i, show sq q = sq q' from h]
  · have h3 := h2 s (mem_Dom.1 hs).2 (mem_Dom.1 hs).1
    exact ⟨_, h3.2.1, h3.2.2⟩
  · refine differentiableOn_pi.2 fun j => differentiableOn_quot ?_ ?_ hX
    · refine Differentiable.differentiableOn ?_
      refine Fin.cases ?_ (fun i => ?_) j
      · show Differentiable ℂ fun q : Fin (m + 1) → ℂ => 1 - ∑ i, q i ^ 2
        fun_prop
      · show Differentiable ℂ fun q : Fin (m + 1) → ℂ => 2 * q i
        fun_prop
    · show DifferentiableOn ℂ (fun q : Fin (m + 1) → ℂ => 1 + ∑ i, q i ^ 2) _
      fun_prop
  · exact differentiableOn_pi.2 fun i => differentiableOn_quot (by fun_prop) (by fun_prop) fun s hs => hs

end LeeYang
