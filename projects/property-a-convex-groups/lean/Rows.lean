import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Section 2.2: one stationary step

A `DescentSystem` keeps what Section 2 uses of the paths or of the radial points: a duration
`a`, labels `lab j p y`, and the key inequality (1). `exists_rows` gives the square roots of the
rows `P_j^x(p, ·)` with properties (1), (2) and (3) of the paper.
-/

open Set Metric Finset

universe u

namespace PropA

/-- The data that Section 2 needs. `lab j p y` is the label `z(y)` at level `j` and center `p`. -/
structure DescentSystem (Z : Type u) [MetricSpace Z] where
  a : Z → Z → ℝ
  B : ℝ
  H : ℝ
  R : ℝ
  M : ℕ
  n₀ : ℕ
  lab : ℕ → Z → Z → Z
  one_le_B : 1 ≤ B
  one_le_H : 1 ≤ H
  one_le_n₀ : 1 ≤ n₀
  one_le_M : 1 ≤ M
  ball_finite : ∀ p : Z, (closedBall p R).Finite
  ball_card : ∀ p : Z, (ball_finite p).toFinset.card ≤ M
  dist_le : ∀ (j : ℕ), n₀ ≤ j → ∀ x p, a x p ≤ j → dist x p ≤ B * j
  lab_mem : ∀ (j : ℕ), n₀ < j → ∀ p y, a y p ≤ j → dist (lab j p y) p ≤ R
  lab_near : ∀ (j : ℕ), n₀ < j → ∀ p y, a y p ≤ j → dist y p ≤ 2 * j / H → lab j p y = p
  descend : ∀ (j : ℕ), n₀ < j → ∀ p x y, a x p ≤ j → a y p ≤ j → dist x y ≤ j / H →
    a x (lab j p y) ≤ j - 1

/-- Normalization is `2`-Lipschitz on vectors of norm at least one. -/
lemma norm_normalize_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : V}
    (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hv0 : 0 < ‖v‖ := by linarith
  have e : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖u - v‖ := by
    have h3 : (‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖ = ‖u‖⁻¹ * (‖v‖ - ‖u‖) := by field_simp
    have h4 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ = |(‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖| := by
      rw [norm_smul, abs_mul, abs_norm, Real.norm_eq_abs]
    rw [h4, h3, abs_mul, abs_of_pos (inv_pos.2 hu0)]
    have h5 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    calc ‖u‖⁻¹ * |‖v‖ - ‖u‖| ≤ 1 * |‖v‖ - ‖u‖| := by gcongr
      _ ≤ ‖u - v‖ := by simpa using h5
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by
        rw [e]; exact norm_add_le _ _
    _ ≤ 1 * ‖u - v‖ + ‖u - v‖ := by
        gcongr
        rw [norm_smul, norm_inv, norm_norm]; gcongr
    _ = 2 * ‖u - v‖ := by ring

variable {Z : Type u} [MetricSpace Z]

namespace DescentSystem

variable (S : DescentSystem Z)

/-- The finite ball of labels at the center `p`. -/
noncomputable def T (p : Z) : Finset Z := (S.ball_finite p).toFinset

lemma mem_T {p z : Z} : z ∈ S.T p ↔ dist z p ≤ S.R := by simp [T]

/-- The constant `K = 2 H √M(R)`. -/
noncomputable def K : ℝ := 2 * S.H * √S.M

/-- The fiber `F_z` in `D_j(p)`. -/
def F (j : ℕ) (p z : Z) : Set Z := {y | S.a y p ≤ j ∧ S.lab j p y = z}

open Classical in
/-- The weight `f_z(x) = max (0, 1 - H d(x, F_z) / j)`, and `0` on an empty fiber. -/
noncomputable def f (j : ℕ) (p x z : Z) : ℝ :=
  if (S.F j p z).Nonempty then max 0 (1 - S.H * infDist x (S.F j p z) / j) else 0

lemma f_nonneg (j : ℕ) (p x z : Z) : 0 ≤ S.f j p x z := by
  unfold f; split_ifs <;> simp

lemma H_pos : 0 < S.H := by linarith [S.one_le_H]

lemma abs_f_sub_le {j : ℕ} (hj : 0 < j) (p x y z : Z) :
    |S.f j p x z - S.f j p y z| ≤ S.H * dist x y / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hH := S.H_pos
  unfold f
  split_ifs with h
  · refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    have h1 : |infDist y (S.F j p z) - infDist x (S.F j p z)| ≤ dist x y := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [infDist_le_infDist_add_dist (s := S.F j p z) (x := y) (y := x), dist_comm x y]
      · linarith [infDist_le_infDist_add_dist (s := S.F j p z) (x := x) (y := y)]
    have h2 : (1 - S.H * infDist x (S.F j p z) / j) - (1 - S.H * infDist y (S.F j p z) / j)
        = S.H * (infDist y (S.F j p z) - infDist x (S.F j p z)) / j := by ring
    rw [h2, abs_div, abs_mul, abs_of_pos hH, abs_of_pos hj']
    simp only [sub_self, abs_zero]
    refine max_le (by positivity) (by gcongr)
  · simp; positivity

lemma exists_of_f_ne_zero {j : ℕ} (hj : 0 < j) {p x z : Z} (h : S.f j p x z ≠ 0) :
    ∃ y, S.a y p ≤ j ∧ S.lab j p y = z ∧ dist x y < j / S.H := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hH := S.H_pos
  unfold f at h
  split_ifs at h with hne
  · have h1 : 0 < 1 - S.H * infDist x (S.F j p z) / j := by
      by_contra h0
      exact h (max_eq_left (not_lt.1 h0))
    have h2 : infDist x (S.F j p z) < j / S.H := by
      rw [lt_div_iff₀ hH]
      have : S.H * infDist x (S.F j p z) / j < 1 := by linarith
      rw [div_lt_one hj'] at this
      linarith
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).1 h2
    exact ⟨y, hy.1, hy.2, hxy⟩
  · exact absurd rfl h

lemma f_lab {j : ℕ} {p x : Z} (hx : S.a x p ≤ j) : S.f j p x (S.lab j p x) = 1 := by
  have hmem : x ∈ S.F j p (S.lab j p x) := ⟨hx, rfl⟩
  unfold f
  rw [ite_eq_left ⟨x, hmem⟩, infDist_zero_of_mem hmem]
  simp

lemma mem_T_of_f_ne_zero {j : ℕ} (hj : S.n₀ < j) {p x z : Z} (h : S.f j p x z ≠ 0) :
    z ∈ S.T p := by
  obtain ⟨y, hy, rfl, -⟩ := S.exists_of_f_ne_zero (by omega) h
  exact S.mem_T.2 (S.lab_mem j hj p y hy)

/-- The vector of weights on the labels. -/
noncomputable def v (j : ℕ) (p x : Z) : EuclideanSpace ℝ (S.T p) :=
  WithLp.toLp 2 fun z => S.f j p x z

lemma one_le_norm_v {j : ℕ} (hj : S.n₀ < j) {p x : Z} (hx : S.a x p ≤ j) :
    1 ≤ ‖S.v j p x‖ := by
  have hm : S.lab j p x ∈ S.T p := S.mem_T.2 (S.lab_mem j hj p x hx)
  have h := PiLp.norm_apply_le (S.v j p x) ⟨_, hm⟩
  simpa [v, S.f_lab hx] using h

lemma norm_v_sub_le {j : ℕ} (hj : S.n₀ < j) (p x y : Z) :
    ‖S.v j p x - S.v j p y‖ ≤ √S.M * (S.H * dist x y / j) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hH := S.H_pos
  have hc : 0 ≤ S.H * dist x y / j := by positivity
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(S.v j p x - S.v j p y) i‖ ^ 2
      ≤ ∑ _i : S.T p, (S.H * dist x y / j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := S.abs_f_sub_le (j := j) (by omega) p x y i
        gcongr
        simpa [v, Real.norm_eq_abs] using this
    _ = (S.T p).card * (S.H * dist x y / j) ^ 2 := by simp
    _ ≤ S.M * (S.H * dist x y / j) ^ 2 := by
        gcongr
        exact S.ball_card p

/-- The square roots `w_z(x)` of the row `P_j^x(p, ·)`. -/
noncomputable def w (j : ℕ) (p x z : Z) : ℝ := ‖S.v j p x‖⁻¹ * S.f j p x z

lemma w_nonneg (j : ℕ) (p x z : Z) : 0 ≤ S.w j p x z :=
  mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (S.f_nonneg _ _ _ _)

lemma f_ne_zero_of_w {j : ℕ} {p x z : Z} (h : S.w j p x z ≠ 0) : S.f j p x z ≠ 0 :=
  right_ne_zero_of_mul h

lemma mem_T_of_w {j : ℕ} (hj : S.n₀ < j) {p x z : Z} (h : S.w j p x z ≠ 0) : z ∈ S.T p :=
  S.mem_T_of_f_ne_zero hj (S.f_ne_zero_of_w h)

/-- The row at `x` charges only centers with remaining duration at most `j - 1`. -/
lemma a_le_of_w {j : ℕ} (hj : S.n₀ < j) {p x z : Z} (hx : S.a x p ≤ j) (h : S.w j p x z ≠ 0) :
    S.a x z ≤ j - 1 := by
  obtain ⟨y, hy, rfl, hxy⟩ := S.exists_of_f_ne_zero (by omega) (S.f_ne_zero_of_w h)
  exact S.descend j hj p x y hx hy hxy.le

/-- The unit vector of the row. -/
noncomputable def wv (j : ℕ) (p x : Z) : EuclideanSpace ℝ (S.T p) :=
  ‖S.v j p x‖⁻¹ • S.v j p x

lemma norm_wv {j : ℕ} (hj : S.n₀ < j) {p x : Z} (hx : S.a x p ≤ j) : ‖S.wv j p x‖ = 1 := by
  have h := S.one_le_norm_v hj hx
  rw [wv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

lemma inner_wv (j : ℕ) (p x y : Z) :
    inner ℝ (S.wv j p x) (S.wv j p y) = ∑ z ∈ S.T p, S.w j p x z * S.w j p y z := by
  rw [PiLp.inner_apply, ← Finset.sum_coe_sort (S.T p)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [wv, v, w, mul_comm]

lemma sum_w_sq {j : ℕ} (hj : S.n₀ < j) {p x : Z} (hx : S.a x p ≤ j) :
    ∑ z ∈ S.T p, S.w j p x z ^ 2 = 1 := by
  have h := S.inner_wv j p x x
  rw [real_inner_self_eq_norm_sq, S.norm_wv hj hx] at h
  simpa [sq] using h.symm

/-- Property (2): the row is stationary near the center. -/
lemma w_stationary {j : ℕ} (hj : S.n₀ < j) {p x : Z}
    (hd : dist x p ≤ j / S.H) {z : Z} (hz : z ≠ p) : S.w j p x z = 0 := by
  by_contra h
  obtain ⟨y, hy, hl, hxy⟩ := S.exists_of_f_ne_zero (by omega) (S.f_ne_zero_of_w h)
  refine hz (hl ▸ S.lab_near j hj p y hy ?_)
  have := dist_triangle_left y p x
  calc dist y p ≤ j / S.H + j / S.H := by linarith
    _ = 2 * j / S.H := by ring

lemma w_center {j : ℕ} (hj : S.n₀ < j) {p x : Z} (hx : S.a x p ≤ j)
    (hd : dist x p ≤ j / S.H) : S.w j p x p = 1 := by
  have h := S.sum_w_sq hj hx
  have hR : (0 : ℝ) ≤ S.R := dist_nonneg.trans (S.lab_mem j hj p x hx)
  rw [Finset.sum_eq_single p (fun z _ hz => by rw [S.w_stationary hj hd hz]; simp)
    (fun hp => absurd (S.mem_T.2 (by simpa using hR)) hp)] at h
  exact (pow_eq_one_iff_of_nonneg (S.w_nonneg j p x p) two_ne_zero).1 h

/-- Property (3), written as a lower bound for the inner product of two rows. -/
lemma le_sum_w_mul {j : ℕ} (hj : S.n₀ < j) {p x y : Z} (hx : S.a x p ≤ j) (hy : S.a y p ≤ j) :
    1 - S.K ^ 2 * dist x y ^ 2 / (2 * j ^ 2) ≤ ∑ z ∈ S.T p, S.w j p x z * S.w j p y z := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have h1 : ‖S.wv j p x - S.wv j p y‖ ≤ S.K * dist x y / j := by
    refine (norm_normalize_sub_le (S.one_le_norm_v hj hx) (S.one_le_norm_v hj hy)).trans ?_
    calc 2 * ‖S.v j p x - S.v j p y‖ ≤ 2 * (√S.M * (S.H * dist x y / j)) := by
          gcongr; exact S.norm_v_sub_le hj p x y
      _ = S.K * dist x y / j := by unfold K; ring
  have h2 : ‖S.wv j p x - S.wv j p y‖ ^ 2 ≤ (S.K * dist x y / j) ^ 2 := by gcongr
  rw [norm_sub_sq_real, S.norm_wv hj hx, S.norm_wv hj hy, S.inner_wv] at h2
  have h3 : (S.K * dist x y / j) ^ 2 = 2 * (S.K ^ 2 * dist x y ^ 2 / (2 * j ^ 2)) := by
    field_simp
  rw [h3] at h2
  linarith

lemma one_le_K : 1 ≤ S.K := by
  have h1 : (1 : ℝ) ≤ √S.M := by
    rw [Real.one_le_sqrt]; exact_mod_cast S.one_le_M
  have := S.one_le_H
  unfold K; nlinarith

end DescentSystem

end PropA
