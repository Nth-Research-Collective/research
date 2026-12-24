import LeeYang.PNSpace
import LeeYang.NoFirstZero

/-! Lemmas 3.2 and 3.3 in the form of the paper. -/

open MvPolynomial Finset Filter Topology Challenge MeasureTheory

namespace LeeYang

variable {m N k : ℕ} (φ : (Fin k → ℂ) ≃ₗ[ℂ] PN m N) {Φ : Co k →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ}

theorem grad_rep (hΦ : ∀ w, (φ w : (Fin (m + 1) → ℂ) → ℂ) = fun q => eval q (Φ w)) (w : Co k)
    (q : Fin (m + 1) → ℂ) :
    grad (φ w : (Fin (m + 1) → ℂ) → ℂ) q = 0 ↔ ∀ i, eval q (pderiv i (Φ w)) = 0 := by
  rw [hΦ, grad_eval]; exact funext_iff

theorem generic_rep (hΦ : ∀ w, (φ w : (Fin (m + 1) → ℂ) → ℂ) = fun q => eval q (Φ w))
    (Δ Θ : PN m N →ₗ[ℂ] PN m N) (ε : ℝ) (w : Co k) :
    Generic (Δ + (ε : ℂ) • Θ) (φ w) ↔ ∀ (t : ℝ) (q : Fin (m + 1) → ℂ),
      eval q (Φ (NormedSpace.exp (t • (coOp φ Δ + ε • coOp φ Θ)) w)) = 0 →
        ∃ i, eval q (pderiv i (Φ (NormedSpace.exp (t • (coOp φ Δ + ε • coOp φ Θ)) w))) ≠ 0 := by
  have h : ∀ w q, (φ w : (Fin (m + 1) → ℂ) → ℂ) q = eval q (Φ w) := fun w q => congrFun (hΦ w) q
  simp only [Generic, expo_eq, coOp_add, grad_rep φ hΦ, h, not_exists, not_and, not_forall]

theorem lem_3_2 : Lem_3_2 := by
  refine fun m N hN => ⟨inferInstance, fun Δ Θ _ _ ε _ k φ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_rep φ
  obtain ⟨one, hone⟩ := rep_surj φ hΦ (g := 1) (by simpa using one_mem_PN m N)
  choose co hco using fun i => rep_surj φ hΦ (g := X i) (by simpa using coord_mem_PN hN i)
  simp only [generic_rep φ hΦ]
  exact generic_ae Φ _ one hone co hco

theorem lieNorm_lt (q : Fin (m + 1) → ℂ) : Challenge.lieNorm q < 1 ↔ Ball q := lieNorm_lt_one_iff q
theorem lieNorm_le (q : Fin (m + 1) → ℂ) : Challenge.lieNorm q ≤ 1 ↔ CBall q := lieNorm_le_one_iff q

theorem lem_3_3 : Lem_3_3 := by
  intro m N _ Δ Θ _ hΘ ε hε p₀ p ev h0 hgen hbad
  obtain ⟨k, ⟨φ⟩⟩ := exists_coords m N
  obtain ⟨Φ, hΦ⟩ := exists_rep φ
  obtain ⟨w₀, rfl⟩ := φ.surjective p₀
  rw [generic_rep φ hΦ] at hgen
  set A := coOp φ Δ + ε • coOp φ Θ with hA
  let W : ℝ → Co k := fun t => NormedSpace.exp (t • A) w₀
  have hev : ∀ w q, ev (φ w) q = eval q (Φ w) := fun w q => congrFun (hΦ w) q
  have hp : ∀ t, p t = φ (W t) := fun t => by simp only [p, W, expo_eq, coOp_add, hA]
  have hW0 : W 0 = w₀ := by simp only [W, zero_smul, NormedSpace.exp_zero]; rfl
  simp only [lieNorm_lt, lieNorm_le, hp, hev] at h0 hbad ⊢
  obtain ⟨M, hM⟩ := totalDegree_phi_le Φ
  obtain ⟨t, ht, q, hq, hz⟩ := hbad
  obtain ⟨t₀, qs, hpos, hqs, hzero, hbefore⟩ := exists_first Φ W (continuous_exp_orbit A w₀)
    (by rwa [hW0]) t ht.le q hq hz
  have hopen : ∀ y, Ball y → eval y (Φ (W t₀)) ≠ 0 := by
    intro y hy hy0
    have h2 := limit_ball Φ M hM _ _ (tendsto_exp_back A w₀ t₀) (by
      filter_upwards [Ioo_mem_nhdsGT hpos] with τ hτ y hy
      exact hbefore _ (by linarith [hτ.2]) (by linarith [hτ.1]) y hy.cball) y hy hy0
    obtain ⟨i, hi⟩ := hgen t₀ y hy0
    exact hi (by change eval y (pderiv i (Φ (W t₀))) = 0; rw [show Φ (W t₀) = 0 from h2]; simp)
  refine ⟨t₀, ⟨⟨hpos, qs, hqs, hzero⟩, ?_⟩, hopen, ⟨qs, ?_, hzero⟩, fun q' hq' h0' => ⟨fun hg => ?_, ?_⟩⟩
  · rintro s ⟨hs, y, hy, hy0⟩
    exact not_lt.1 fun h => hbefore s hs.le h y hy hy0
  · exact ((lieNorm_le qs).2 hqs).antisymm (not_lt.1 fun h => hopen qs ((lieNorm_lt qs).1 h) hzero)
  · obtain ⟨i, hi⟩ := hgen t₀ q' h0'
    exact hi ((grad_rep φ hΦ _ q').1 hg i)
  · rintro ⟨τ₀, γ, hτ₀, hγ, hγt, hO⟩
    obtain ⟨i, hi⟩ := hgen t₀ q' h0'
    obtain ⟨K, hK⟩ := hO.bound
    obtain ⟨τ, hτ, y, hy, hy0⟩ := step_back Φ M hM (coOp φ Δ) (coOp φ Θ) (dil_gen φ hΘ hΦ) ε hε (W t₀) q' i hi γ K
      (by
        filter_upwards [Ioo_mem_nhdsGT hτ₀, hK] with τ hτ h1
        refine ⟨hγ τ hτ, ?_⟩
        rw [← coOp_apply, hev, Real.norm_of_nonneg (sq_nonneg τ)] at h1
        exact h1) hγt t₀ hpos
    refine hbefore (t₀ - τ) (by linarith [hτ.2]) (by linarith [hτ.1]) y hy ?_
    show eval y (Φ (NormedSpace.exp ((t₀ - τ) • A) w₀)) = 0
    rw [exp_back]; exact hy0

end LeeYang
