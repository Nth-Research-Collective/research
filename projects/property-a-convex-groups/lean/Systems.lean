import Vectors
import FiniteSets
import Compression

/-!
# Sections 2.1 and 2.2: the paths and the radial points give descent systems

The constants are those of the paper.
-/

open Set Metric
open scoped NNReal

universe u

namespace PropA

variable {X : Type u} [MetricSpace X]

lemma IsNet.nonneg [Nonempty X] {b : ℝ} {Z : Set X} (h : IsNet b Z) : 0 ≤ b := by
  obtain ⟨z, hz, -⟩ := h (Classical.arbitrary X)
  exact dist_nonneg.trans (mem_closedBall.1 hz)

lemma IsNet.exists_dist_le {b : ℝ} {Z : Set X} (h : IsNet b Z) (x : X) :
    ∃ z : Z, dist (z : X) x ≤ b := by
  obtain ⟨z, hz, hZ⟩ := h x
  exact ⟨⟨z, hZ⟩, hz⟩

lemma IsNet.nonempty [Nonempty X] {b : ℝ} {Z : Set X} (h : IsNet b Z) : Nonempty Z :=
  ⟨(h.exists_dist_le (Classical.arbitrary X)).choose⟩

lemma UniformlyLocallyFinite.finite {Z : Type u} [MetricSpace Z] (h : UniformlyLocallyFinite Z)
    (x : Z) (r : ℝ) : (closedBall x r).Finite := by
  obtain ⟨M, hM⟩ := h r
  exact Set.finite_of_encard_le_coe (hM x)

/-- The path case: coarse convexity gives a descent system on each net. -/
theorem exists_descentSystem_of_coarselyConvex [Nonempty X] (hX : CoarselyConvex X) {b : ℝ}
    {Z : Set X} (hb : IsNet b Z) (hZ : UniformlyLocallyFinite Z) :
    Nonempty (DescentSystem Z) := by
  classical
  obtain ⟨lam, E, k, C, θ, 𝓛, hlam, hE, hk, hC, hθ, hjoin, hqg, hconv, hpar⟩ := hX
  have hb0 := hb.nonneg
  have hlam0 : 0 < lam := by linarith
  choose γ hγ hγ0 hγ1 using hjoin
  choose near hnear using hb.exists_dist_le
  -- duration bounds
  have hdur : ∀ x p : X, (γ x p).dur ≤ lam * (dist x p + k) := fun x p => by
    have h := (hqg _ (hγ x p) 0 ⟨le_rfl, (γ x p).dur_nonneg⟩ _ ⟨(γ x p).dur_nonneg, le_rfl⟩).1
    rw [hγ0, hγ1, zero_sub, abs_neg, abs_of_nonneg (γ x p).dur_nonneg] at h
    rw [← inv_mul_le_iff₀ hlam0]; linarith
  have hdist : ∀ x p : X, dist x p ≤ lam * (γ x p).dur + k := fun x p => by
    have h := (hqg _ (hγ x p) 0 ⟨le_rfl, (γ x p).dur_nonneg⟩ _ ⟨(γ x p).dur_nonneg, le_rfl⟩).2
    rwa [hγ0, hγ1, zero_sub, abs_neg, abs_of_nonneg (γ x p).dur_nonneg] at h
  have hw0 : 0 ≤ E + C + b := by linarith
  set w : ℝ≥0 := ⟨E + C + b, hw0⟩
  set H : ℝ := max (6 * lam) (1 + θ w)
  have hH6 : 6 * lam ≤ H := le_max_left _ _
  have hHθ : 1 + (θ w : ℝ) ≤ H := le_max_right _ _
  have hH0 : 0 < H := by linarith
  set n₀ : ℕ := ⌈max H (2 * (1 + lam * k))⌉₊
  have hlk : 0 ≤ lam * k := by positivity
  have hn : ∀ j : ℕ, n₀ < j → H < j ∧ 2 * (1 + lam * k) < j := fun j hj => by
    have h1 : max H (2 * (1 + lam * k)) ≤ n₀ := Nat.le_ceil _
    have h2 : (n₀ : ℝ) < j := by exact_mod_cast hj
    exact ⟨(le_max_left _ _).trans_lt (h1.trans_lt h2),
      (le_max_right _ _).trans_lt (h1.trans_lt h2)⟩
  have hn₀ : 1 ≤ n₀ := Nat.ceil_pos.2 (lt_of_lt_of_le hH0 (le_max_left _ _))
  set R : ℝ := lam * H + k + b
  have hR : 0 ≤ R := by positivity
  obtain ⟨M, hM⟩ := hZ R
  -- the point `q(y)` on the path from `y` to `p`
  let q : ℕ → Z → Z → X := fun j p y => (γ y p).toFun ((1 - H / j) * (γ y p).dur)
  let lab : ℕ → Z → Z → Z := fun j p y => if dist y p ≤ 2 * j / H then p else near (q j p y)
  have hqp : ∀ j : ℕ, n₀ < j → ∀ p y : Z, (γ y p).dur ≤ j → dist (q j p y) p ≤ lam * H + k := by
    intro j hj p y hy
    have hj0 : (0 : ℝ) < j := hH0.trans (hn j hj).1
    have hu : H / j ≤ 1 := (div_le_one hj0).2 (hn j hj).1.le
    have hu0 : 0 ≤ H / j := by positivity
    have hd := (γ y p).dur_nonneg
    have h := (hqg _ (hγ y p) ((1 - H / j) * (γ y p).dur)
      ⟨mul_nonneg (by linarith) hd, by nlinarith⟩ _ ⟨hd, le_rfl⟩).2
    rw [hγ1] at h
    have e : |(1 - H / j) * (γ y p).dur - (γ y p).dur| = H / j * (γ y p).dur := by
      rw [show (1 - H / j) * (γ y p).dur - (γ y p).dur = -(H / j * (γ y p).dur) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    rw [e] at h
    have h2 : H / j * (γ y p).dur ≤ H := by
      calc H / j * (γ y p).dur ≤ H / j * j := by gcongr
        _ = H := by field_simp
    calc dist (q j p y) p ≤ lam * (H / j * (γ y p).dur) + k := h
      _ ≤ lam * H + k := by gcongr
  refine ⟨{
    a := fun x p => (γ x p).dur
    B := lam + k
    H := H
    R := R
    M := M
    n₀ := n₀
    lab := lab
    one_le_B := by linarith
    one_le_H := by linarith
    one_le_n₀ := hn₀
    one_le_M := ?_
    ball_finite := fun p => hZ.finite p R
    ball_card := fun p => ?_
    dist_le := fun j hj x p hx => ?_
    lab_mem := fun j hj p y hy => ?_
    lab_near := fun j _ p y _ hd => ite_eq_left hd
    descend := fun j hj p x y hx hy hxy => ?_ }⟩
  · have p : Z := hb.nonempty.some
    have h1 : (1 : ℕ∞) ≤ (closedBall p R).encard :=
      Set.one_le_encard_iff_nonempty.2 ⟨p, mem_closedBall_self hR⟩
    exact_mod_cast h1.trans (hM p)
  · have := hM p
    rw [(hZ.finite p R).encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hn₀.trans hj
    calc dist x p ≤ lam * (γ x p).dur + k := hdist x p
      _ ≤ lam * j + k * j := by gcongr; exact le_mul_of_one_le_right hk hj1
      _ = (lam + k) * j := by ring
  · simp only [lab]
    split_ifs with h
    · simpa using hR
    · show dist (near (q j p y) : X) p ≤ R
      calc dist (near (q j p y) : X) p ≤ dist (near (q j p y) : X) (q j p y) + dist (q j p y) p :=
          dist_triangle _ _ _
        _ ≤ b + (lam * H + k) := add_le_add (hnear _) (hqp j hj p y hy)
        _ = R := by simp only [R]; ring
  · obtain ⟨hjH, hjk⟩ := hn j hj
    have hj0 : (0 : ℝ) < j := hH0.trans hjH
    simp only [lab]
    split_ifs with h
    · -- the stationary branch
      have h1 : dist x p ≤ 3 * j / H := by
        calc dist x p ≤ dist x y + dist y p := dist_triangle _ _ _
          _ ≤ j / H + 2 * j / H := add_le_add hxy h
          _ = 3 * j / H := by ring
      have h2 : lam * (3 * j / H) ≤ j / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hH0 two_pos]
        nlinarith
      have h3 : (γ x p).dur ≤ lam * (dist x p + k) := hdur x p
      nlinarith [mul_le_mul_of_nonneg_left h1 hlam0.le]
    · -- the nonstationary branch
      have hu : H / j ≤ 1 := (div_le_one hj0).2 hjH.le
      have hu0 : 0 ≤ H / j := by positivity
      have hdx := (γ x p).dur_nonneg
      have hdy := (γ y p).dur_nonneg
      have h1 : dist (q j p x) (q j p y) ≤ E + C := by
        have h := hconv _ (hγ x p) _ (hγ y p) _ ⟨hdx, le_rfl⟩ _ ⟨hdy, le_rfl⟩ (1 - H / j)
          ⟨by linarith, by linarith⟩
        rw [hγ1, hγ1, hγ0, hγ0, dist_self] at h
        have h2 : H / j * dist (x : X) y ≤ 1 := by
          calc H / j * dist (x : X) y ≤ H / j * (j / H) := by gcongr; exact hxy
            _ = 1 := by field_simp
        calc dist (q j p x) (q j p y) ≤ _ := h
          _ = E * (H / j * dist (x : X) y) + C := by ring
          _ ≤ E * 1 + C := by gcongr
          _ = E + C := by ring
      have h2 : dist (q j p x) (near (q j p y)) ≤ E + C + b :=
        (dist_triangle _ (q j p y) _).trans
          (add_le_add h1 (by rw [dist_comm]; exact hnear _))
      -- compare with the path to the new center at its final time
      set z := near (q j p y)
      have h3 := hpar _ (hγ x p) _ (hγ x z) ((1 - H / j) * (γ x p).dur)
        ⟨mul_nonneg (by linarith) hdx, by nlinarith⟩ _ ⟨(γ x z).dur_nonneg, le_rfl⟩
      rw [hγ0, hγ0, hγ1, nndist_self, zero_add] at h3
      have h4 : (θ (nndist (q j p x) z) : ℝ) ≤ θ w := by
        have h2' : nndist (q j p x) (z : X) ≤ w := by
          rw [← NNReal.coe_le_coe, coe_nndist]; exact h2
        exact_mod_cast hθ h2'
      have h5 : (1 - H / j) * (γ x p).dur ≤ j - H := by
        calc (1 - H / j) * (γ x p).dur ≤ (1 - H / j) * j := by gcongr
          _ = j - H := by field_simp
      have h6 := (neg_le_abs _).trans (h3.trans h4)
      show (γ x z).dur ≤ j - 1
      linarith

/-- The radial case. -/
theorem exists_descentSystem_of_radial [Nonempty X] {E D : ℝ} (hE : 1 ≤ E) (hD : 0 ≤ D)
    (hX : RadialHypotheses X E D) {b : ℝ} {Z : Set X} (hb : IsNet b Z)
    (hZ : UniformlyLocallyFinite Z) : Nonempty (DescentSystem Z) := by
  classical
  obtain ⟨m, hm⟩ := hX
  have hb0 := hb.nonneg
  choose near hnear using hb.exists_dist_le
  set H : ℝ := max 6 (1 + E + 2 * D + b)
  have hH6 : 6 ≤ H := le_max_left _ _
  have hHE : 1 + E + 2 * D + b ≤ H := le_max_right _ _
  have hH0 : 0 < H := by linarith
  set n₀ : ℕ := ⌈H⌉₊
  have hn : ∀ j : ℕ, n₀ < j → H < j := fun j hj =>
    (Nat.le_ceil H).trans_lt (by exact_mod_cast hj)
  have hn₀ : 1 ≤ n₀ := Nat.ceil_pos.2 hH0
  set R : ℝ := H + D + b
  have hR : 0 ≤ R := by positivity
  obtain ⟨M, hM⟩ := hZ R
  let lab : ℕ → Z → Z → Z := fun j p y =>
    if dist y p ≤ 2 * j / H then p else near (m (H / j) p y)
  have hu : ∀ j : ℕ, n₀ < j → H / j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one (hH0.trans (hn j hj))).2 (hn j hj).le⟩
  refine ⟨{
    a := fun x p => dist x p
    B := 1
    H := H
    R := R
    M := M
    n₀ := n₀
    lab := lab
    one_le_B := le_rfl
    one_le_H := by linarith
    one_le_n₀ := hn₀
    one_le_M := ?_
    ball_finite := fun p => hZ.finite p R
    ball_card := fun p => ?_
    dist_le := fun j _ x p hx => by rwa [one_mul]
    lab_mem := fun j hj p y hy => ?_
    lab_near := fun j _ p y _ hd => ite_eq_left hd
    descend := fun j hj p x y hx hy hxy => ?_ }⟩
  · have p : Z := hb.nonempty.some
    have h1 : (1 : ℕ∞) ≤ (closedBall p R).encard :=
      Set.one_le_encard_iff_nonempty.2 ⟨p, mem_closedBall_self hR⟩
    exact_mod_cast h1.trans (hM p)
  · have := hM p
    rw [(hZ.finite p R).encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  · have hj0 : (0 : ℝ) < j := hH0.trans (hn j hj)
    simp only [lab]
    split_ifs with h
    · simpa using hR
    · have h1 := (hm _ (hu j hj) p y y).1
      have h2 : H / j * dist (p : X) y ≤ H := by
        calc H / j * dist (p : X) y ≤ H / j * j := by
              gcongr; rw [dist_comm]; exact hy
          _ = H := by field_simp
      show dist (near (m (H / j) p y) : X) p ≤ R
      calc dist (near (m (H / j) p y) : X) p
          ≤ dist (near (m (H / j) p y) : X) (m (H / j) p y) + dist (m (H / j) (p : X) y) p :=
            dist_triangle _ _ _
        _ ≤ b + (H + D) := add_le_add (hnear _) (by rw [dist_comm]; linarith)
        _ = R := by simp only [R]; ring
  · have hjH := hn j hj
    have hj0 : (0 : ℝ) < j := hH0.trans hjH
    simp only [lab]
    split_ifs with h
    · have h1 : dist x p ≤ 3 * j / H := by
        calc dist x p ≤ dist x y + dist y p := dist_triangle _ _ _
          _ ≤ j / H + 2 * j / H := add_le_add hxy h
          _ = 3 * j / H := by ring
      have h2 : 3 * j / H ≤ j / 2 := by
        rw [div_le_div_iff₀ hH0 two_pos]; nlinarith
      linarith
    · obtain ⟨-, h2, h3⟩ := hm _ (hu j hj) p x y
      have h4 : (1 - H / j) * dist (p : X) x ≤ j - H := by
        have := (hu j hj).2
        calc (1 - H / j) * dist (p : X) x ≤ (1 - H / j) * j := by
              gcongr; rw [dist_comm]; exact hx
          _ = j - H := by field_simp
      have h5 : H / j * E * dist (x : X) y ≤ E := by
        calc H / j * E * dist (x : X) y ≤ H / j * E * (j / H) := by gcongr; exact hxy
          _ = E := by field_simp
      have h6 := hnear (m (H / j) p y)
      show dist (x : X) (near (m (H / j) p y)) ≤ j - 1
      have t1 := dist_triangle (x : X) (m (H / j) p x) (near (m (H / j) p y))
      have t2 := dist_triangle (m (H / j) (p : X) x) (m (H / j) p y) (near (m (H / j) p y))
      rw [dist_comm (near _ : X)] at h6
      linarith

theorem DescentSystem.mainConclusion {Z : Type u} [MetricSpace Z] [Nonempty Z]
    (S : DescentSystem Z) (hZ : UniformlyLocallyFinite Z) : MainConclusion Z :=
  have h := S.hasDescentVectors
  ⟨h, h.propertyA, h.propertyA.finiteSets hZ, h.logCompressionMap, h.logCompressionMap.half_le⟩

theorem theorem_1_1 : Theorem_1_1.{u} := fun _ _ _ hX _ _ hb hZ =>
  have := hb.nonempty
  (exists_descentSystem_of_coarselyConvex hX hb hZ).some.mainConclusion hZ

theorem theorem_2_1 : Theorem_2_1.{u} := fun _ _ _ _ _ hb hZ _ _ hE hD hX =>
  have := hb.nonempty
  (exists_descentSystem_of_radial hE hD hX hb hZ).some.mainConclusion hZ

end PropA
