import NoiseWindows.Jet

/-!
# Series with polynomially bounded two-jets

If the two-jet of `F m` is at most `C r^K (m+1)² q^m` with `q ≤ 1 - 1/(c r)`, then `∑ F m` is `C²`
with polynomially bounded two-jet, and it may be differentiated term by term.
-/

noncomputable section

namespace NoiseWindows

open Filter Topology

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- `∑ (m+1)² q^m ≤ 2/(1-q)³`. -/
lemma sq_geom {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * q ^ m) ∧
      ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * q ^ m ≤ 2 / (1 - q) ^ 3 := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one 2 hq
  have hle : ∀ m : ℕ, ((m : ℝ) + 1) ^ 2 * q ^ m ≤ 2 * (((m + 2).choose 2 : ℕ) * q ^ m) := by
    intro m
    have : ((m + 2).choose 2 : ℝ) = (m + 2) * (m + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [this]
    have : 0 ≤ q ^ m := by positivity
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) this]
  have hs2 := hs.mul_left 2
  have hsum : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * q ^ m) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hle hs2.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs2.summable).trans ?_⟩
  rw [hs2.tsum_eq]; norm_num; ring_nf; rfl

/-- Term-by-term differentiation, twice, with locally summable bounds. -/
lemma c2_tsum {F : ℕ → D → V} (hF : ∀ m, ContDiff ℝ 2 (F m))
    (hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ m, ∀ S ∈ Metric.ball (0 : D) R,
      JB (F m) S (u m) (u m) (u m)) :
    ContDiff ℝ 2 (fun S => ∑' m, F m S) ∧
      (∀ S, HasFDerivAt (fun S => ∑' m, F m S) (∑' m, fderiv ℝ (F m) S) S) ∧
      (∀ S, HasFDerivAt (fun S => ∑' m, fderiv ℝ (F m) S)
        (∑' m, fderiv ℝ (fderiv ℝ (F m)) S) S) := by
  have d1 : ∀ m, Differentiable ℝ (F m) := fun m => (hF m).differentiable (by norm_num)
  have c1 : ∀ m, ContDiff ℝ 1 (fderiv ℝ (F m)) := fun m => (hF m).fderiv_right (by norm_num)
  have d2 : ∀ m, Differentiable ℝ (fderiv ℝ (F m)) := fun m => (c1 m).differentiable (by norm_num)
  have mem : ∀ S : D, S ∈ Metric.ball (0 : D) (‖S‖ + 1) := fun S => by simp
  have H1 : ∀ S, HasFDerivAt (fun S => ∑' m, F m S) (∑' m, fderiv ℝ (F m) S) S := by
    intro S
    obtain ⟨u, hu, h⟩ := hb (‖S‖ + 1)
    exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (fun m x _ => (d1 m x).hasFDerivAt)
      (fun m x hx => (h m x hx).h1) (mem S)
      (Summable.of_norm_bounded hu fun m => (h m S (mem S)).h0) (mem S)
  have H2 : ∀ S, HasFDerivAt (fun S => ∑' m, fderiv ℝ (F m) S)
      (∑' m, fderiv ℝ (fderiv ℝ (F m)) S) S := by
    intro S
    obtain ⟨u, hu, h⟩ := hb (‖S‖ + 1)
    exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (fun m x _ => (d2 m x).hasFDerivAt)
      (fun m x hx => (h m x hx).h2) (mem S)
      (Summable.of_norm_bounded hu fun m => (h m S (mem S)).h1) (mem S)
  refine ⟨?_, H1, H2⟩
  have e1 : fderiv ℝ (fun S => ∑' m, F m S) = fun S => ∑' m, fderiv ℝ (F m) S :=
    funext fun S => (H1 S).fderiv
  have e2 : fderiv ℝ (fun S => ∑' m, fderiv ℝ (F m) S)
      = fun S => ∑' m, fderiv ℝ (fderiv ℝ (F m)) S := funext fun S => (H2 S).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun S => (H1 S).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_fderiv, e2]
  refine ⟨fun S => (H2 S).differentiableAt, continuous_iff_continuousAt.2 fun S => ?_⟩
  obtain ⟨u, hu, h⟩ := hb (‖S‖ + 1)
  refine ContinuousOn.continuousAt (s := Metric.ball 0 (‖S‖ + 1)) ?_
    (Metric.isOpen_ball.mem_nhds (mem S))
  exact continuousOn_tsum (fun m => ((c1 m).continuous_fderiv (by norm_num)).continuousOn) hu
    fun m x hx => (h m x hx).h2

/-- The series lemma used for the steady response. -/
theorem PB_tsum {r : D → ℝ} (hr : ∀ S, 1 ≤ r S) (hrb : ∀ S, r S ≤ 1 + ‖S‖ ^ 2)
    {F : ℕ → D → V} (hF : ∀ m, ContDiff ℝ 2 (F m)) {C c : ℝ} {K : ℕ} (hC : 0 ≤ C) (hc : 1 ≤ c)
    (h : ∀ m S, JB (F m) S (C * r S ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * r S)⁻¹) ^ m))
      (C * r S ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * r S)⁻¹) ^ m))
      (C * r S ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * r S)⁻¹) ^ m))) :
    PB r (fun S => ∑' m, F m S) ∧ (∀ S, Summable fun m => fderiv ℝ (F m) S) ∧
      ∀ S, HasFDerivAt (fun S => ∑' m, F m S) (∑' m, fderiv ℝ (F m) S) S := by
  have hq0 : ∀ t : ℝ, 1 ≤ t → 0 ≤ 1 - (c * t)⁻¹ ∧ 1 - (c * t)⁻¹ < 1 := by
    intro t ht
    have h1 : 1 ≤ c * t := by nlinarith
    exact ⟨by linarith [inv_le_one_of_one_le₀ h1], by linarith [inv_pos.2 (zero_lt_one.trans_le h1)]⟩
  have hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ m, ∀ S ∈ Metric.ball (0 : D) R,
      JB (F m) S (u m) (u m) (u m) := by
    intro R
    have hR : 1 ≤ 1 + R ^ 2 := by nlinarith [sq_nonneg R]
    refine ⟨fun m => C * (1 + R ^ 2) ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * (1 + R ^ 2))⁻¹) ^ m),
      ((sq_geom (hq0 _ hR).1 (hq0 _ hR).2).1).mul_left _, fun m S hS => ?_⟩
    have hS' : ‖S‖ < R := by simpa using hS
    have h1 : r S ≤ 1 + R ^ 2 := (hrb S).trans (by nlinarith [norm_nonneg S])
    have h2 := hr S
    have h3 : 1 - (c * r S)⁻¹ ≤ 1 - (c * (1 + R ^ 2))⁻¹ := by
      have : (c * (1 + R ^ 2))⁻¹ ≤ (c * r S)⁻¹ := by
        apply inv_anti₀ (by positivity); gcongr
      linarith
    have h4 := (hq0 _ h2).1
    have key : C * r S ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * r S)⁻¹) ^ m)
        ≤ C * (1 + R ^ 2) ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * (1 + R ^ 2))⁻¹) ^ m) := by
      gcongr
    exact (h m S).mono key key key
  obtain ⟨hC2, H1, H2⟩ := c2_tsum hF hb
  have hsm : ∀ S, Summable fun m => fderiv ℝ (F m) S := fun S =>
    Summable.of_norm_bounded ((sq_geom (hq0 _ (hr S)).1 (hq0 _ (hr S)).2).1.mul_left _)
      fun m => (h m S).h1
  refine ⟨⟨hC2, C * (2 * c ^ 3), K + 3, by positivity, fun S => ?_⟩, hsm, H1⟩
  have hS := hr S
  have hg := sq_geom (hq0 _ hS).1 (hq0 _ hS).2
  have hsum : Summable fun m : ℕ => C * r S ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * r S)⁻¹) ^ m) :=
    hg.1.mul_left _
  have htot : ∑' m : ℕ, C * r S ^ K * (((m : ℝ) + 1) ^ 2 * (1 - (c * r S)⁻¹) ^ m)
      ≤ C * (2 * c ^ 3) * r S ^ (K + 3) := by
    rw [tsum_mul_left]
    have : 2 / (1 - (1 - (c * r S)⁻¹)) ^ 3 = 2 * c ^ 3 * r S ^ 3 := by
      rw [sub_sub_cancel, inv_pow, div_inv_eq_mul]; ring
    calc _ ≤ C * r S ^ K * (2 * c ^ 3 * r S ^ 3) := by
          rw [← this]; exact mul_le_mul_of_nonneg_left hg.2 (by positivity)
      _ = _ := by rw [pow_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · exact (tsum_of_norm_bounded hsum.hasSum fun m => (h m S).h0).trans htot
  · rw [(H1 S).fderiv]
    exact (tsum_of_norm_bounded hsum.hasSum fun m => (h m S).h1).trans htot
  · have e1 : fderiv ℝ (fun S => ∑' m, F m S) = fun S => ∑' m, fderiv ℝ (F m) S :=
      funext fun S => (H1 S).fderiv
    rw [e1, (H2 S).fderiv]
    exact (tsum_of_norm_bounded hsum.hasSum fun m => (h m S).h2).trans htot

/-- Two-jet of a power `v^m` when `‖v‖ ≤ q`. -/
lemma JB.geom {v : D → ℂ} (hv : ContDiff ℝ 2 v) {S : D} {q a : ℝ} (hq : 1 / 2 ≤ q) (ha : 1 ≤ a)
    (h : JB v S q a a) (m : ℕ) :
    JB (fun S => v S ^ m) S (q ^ m) (2 * a * m * q ^ m) (4 * a ^ 2 * m ^ 2 * q ^ m) := by
  induction m with
  | zero =>
    have h1 : fderiv ℝ (fun S => v S ^ 0) = fun _ => 0 := by funext S; simp
    have h2 : fderiv ℝ (fderiv ℝ (fun S => v S ^ 0)) S = 0 := by rw [h1]; exact fderiv_const_apply _
    exact ⟨by simp, by rw [h1]; simp, by rw [h2]; simp⟩
  | succ m ih =>
    have := ih.mul (hv.pow m) hv h
    simp only [pow_succ (v _) m]
    have hq0 : 0 < q := by linarith
    have hp : 0 < q ^ m := by positivity
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hqa : a ≤ 2 * a * q := by nlinarith
    refine this.mono (by rw [pow_succ]) ?_ ?_
    · push_cast
      calc q ^ m * a + 2 * a * m * q ^ m * q ≤ q ^ m * (2 * a * q) + 2 * a * m * q ^ m * q := by gcongr
        _ = _ := by ring
    · push_cast
      have ha2 : a ≤ a ^ 2 := by nlinarith
      calc q ^ m * a + 2 * (2 * a * m * q ^ m * a) + 4 * a ^ 2 * m ^ 2 * q ^ m * q
          ≤ q ^ m * (2 * a ^ 2 * q) + 2 * (2 * a * m * q ^ m * (2 * a * q))
              + 4 * a ^ 2 * m ^ 2 * q ^ m * q := by
            gcongr; nlinarith
        _ ≤ 4 * a ^ 2 * (m + 1) ^ 2 * q ^ (m + 1) := by
            have h1 : 0 ≤ a ^ 2 * q ^ m * q := by positivity
            have h2 : 4 * a ^ 2 * ((m : ℝ) + 1) ^ 2 * q ^ (m + 1)
              = q ^ m * (2 * a ^ 2 * q) + 2 * (2 * a * m * q ^ m * (2 * a * q))
                + 4 * a ^ 2 * m ^ 2 * q ^ m * q + 2 * (a ^ 2 * q ^ m * q) := by ring
            linarith

end NoiseWindows
