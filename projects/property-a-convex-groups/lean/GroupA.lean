import Transfer
import ReducedExact
import Mathlib.Data.Set.Finite.List

/-!
# Corollary 3.4: groups acting on spaces with Property A

* `exists_properLeftInvariant`: a countable group has a proper left-invariant metric. The paper
  uses a weighted word length. Here the metric comes from an exhaustion by finite symmetric sets
  with `S n * S n ⊆ S (n+1)`.
* `kernelData_of_propertyA`: Property A of a proper left-invariant metric gives Ozawa's kernels.
* `group_conclusion`: the two conclusions for a metrically proper action.
-/

open Set Metric

universe u v w

namespace PropA

section ProperMetric

/-! ### A proper left-invariant metric on a countable group -/

variable (G : Type u) [Group G]

/-- A length function with finite balls. -/
structure LengthFn where
  len : G → ℕ
  len_one : len 1 = 0
  eq_one : ∀ g, len g = 0 → g = 1
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul : ∀ g h, len (g * h) ≤ len g + len h
  finite : ∀ n : ℕ, {g | len g ≤ n}.Finite

variable {G}

/-- The weight of a list of generators, with weight `w g` for each letter `g`. -/
def listWeight (w : G → ℕ) (l : List G) : ℕ := (l.map w).sum

/-- For symmetric positive weights with finite sublevel sets, the weighted word length is a length
function. -/
theorem exists_lengthFn [Countable G] : Nonempty (LengthFn G) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat G
  -- symmetric weights `w g = 1 + min (e g) (e g⁻¹)`
  let w : G → ℕ := fun g => 1 + min (e g) (e g⁻¹)
  have hw1 : ∀ g, 1 ≤ w g := fun g => Nat.le_add_right _ _
  have hwinv : ∀ g, w g⁻¹ = w g := fun g => by simp only [w, inv_inv, min_comm]
  have hwfin : ∀ n : ℕ, {g | w g ≤ n}.Finite := fun n => by
    have h1 : {g | e g ≤ n}.Finite := (Set.finite_Iic n).preimage he.injOn
    refine (h1.union (h1.preimage inv_injective.injOn)).subset fun g hg => ?_
    have hg' : 1 + min (e g) (e g⁻¹) ≤ n := hg
    rcases min_choice (e g) (e g⁻¹) with h | h
    · left; show e g ≤ n; omega
    · right; show e g⁻¹ ≤ n; omega
  have hex : ∀ g : G, ∃ n, ∃ l : List G, l.prod = g ∧ listWeight w l = n := fun g =>
    ⟨_, [g], by simp, rfl⟩
  let len : G → ℕ := fun g => Nat.find (hex g)
  have hspec : ∀ g, ∃ l : List G, l.prod = g ∧ listWeight w l = len g := fun g =>
    Nat.find_spec (hex g)
  have hle : ∀ l : List G, len l.prod ≤ listWeight w l := fun l => Nat.find_min' _ ⟨l, rfl, rfl⟩
  have hinv : ∀ g, len g⁻¹ ≤ len g := fun g => by
    obtain ⟨l, hl, hlw⟩ := hspec g
    have h1 := hle (l.map fun x => x⁻¹).reverse
    rw [← List.prod_inv_reverse, hl] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← hlw]
    simp only [listWeight, List.map_reverse, List.map_map, List.sum_reverse]
    congr 1
    exact List.map_congr_left fun x _ => hwinv x
  refine ⟨⟨len, ?_, fun g hg => ?_, fun g => ?_, fun g h => ?_, fun n => ?_⟩⟩
  · exact Nat.le_zero.1 (hle [])
  · obtain ⟨l, hl, hlw⟩ := hspec g
    rw [hg] at hlw
    cases l with
    | nil => exact hl.symm
    | cons x l =>
      have := hw1 x
      simp only [listWeight, List.map_cons, List.sum_cons] at hlw
      omega
  · refine le_antisymm (hinv g) ?_
    simpa using hinv g⁻¹
  · obtain ⟨l, hl, hlw⟩ := hspec g
    obtain ⟨m, hm, hmw⟩ := hspec h
    have h1 := hle (l ++ m)
    rw [List.prod_append, hl, hm] at h1
    rw [← hlw, ← hmw]
    simpa [listWeight] using h1
  · -- words of weight at most `n` have at most `n` letters, each of weight at most `n`
    have hlists : ∀ k : ℕ, {l : List G | l.length ≤ k ∧ ∀ x ∈ l, w x ≤ n}.Finite := fun k => by
      have : Finite {g | w g ≤ n} := (hwfin n).to_subtype
      refine ((List.finite_length_le {g | w g ≤ n} k).image (List.map Subtype.val)).subset ?_
      rintro l ⟨hl, hx⟩
      refine ⟨l.attach.map fun x => ⟨x.1, hx x.1 x.2⟩, ?_, ?_⟩
      · show (l.attach.map _).length ≤ k
        simpa using hl
      simp [List.map_map, Function.comp_def]
    refine ((hlists n).image List.prod).subset fun g hg => ?_
    obtain ⟨l, hl, hlw⟩ := hspec g
    have hg' : listWeight w l ≤ n := hlw ▸ hg
    refine ⟨l, ⟨?_, fun x hx => ?_⟩, hl⟩
    · refine le_trans ?_ hg'
      calc l.length = (l.map fun _ => 1).sum := by simp
        _ ≤ listWeight w l := List.sum_le_sum fun x _ => hw1 x
    · refine le_trans ?_ hg'
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hx)

/-- The metric of a length function. -/
@[reducible] noncomputable def LengthFn.metric (L : LengthFn G) : MetricSpace G where
  dist g h := L.len (g⁻¹ * h)
  dist_self g := by simp [L.len_one]
  dist_comm g h := by rw [← L.len_inv (g⁻¹ * h)]; simp
  dist_triangle g h k := by
    have := L.len_mul (g⁻¹ * h) (h⁻¹ * k)
    rw [show g⁻¹ * h * (h⁻¹ * k) = g⁻¹ * k by group] at this
    exact_mod_cast this
  eq_of_dist_eq_zero {g h} hgh := by
    have h1 : L.len (g⁻¹ * h) = 0 := by exact_mod_cast hgh
    exact inv_mul_eq_one.1 (L.eq_one _ h1)

theorem exists_properLeftInvariant [Countable G] :
    ∃ m : MetricSpace G, IsProperLeftInvariant G m := by
  obtain ⟨L⟩ := exists_lengthFn (G := G)
  refine ⟨L.metric, fun g x y => ?_, fun x r => ?_⟩
  · show ((L.len ((g * x)⁻¹ * (g * y)) : ℕ) : ℝ) = L.len (x⁻¹ * y)
    rw [show (g * x)⁻¹ * (g * y) = x⁻¹ * y by group]
  · refine ((L.finite ⌈r⌉₊).preimage (f := fun y => y⁻¹ * x) ?_).subset fun y hy => ?_
    · intro a _ b _ hab
      exact inv_injective (mul_right_cancel hab)
    · have h1 : ((L.len (y⁻¹ * x) : ℕ) : ℝ) ≤ r := hy
      show L.len (y⁻¹ * x) ≤ ⌈r⌉₊
      exact_mod_cast h1.trans (Nat.le_ceil r)

end ProperMetric

section Kernels

variable {G : Type u} [Group G]

/-- Property A of a proper left-invariant metric gives the kernels of Ozawa's criterion. The
vector at `s` is the square root of the probability at `s⁻¹`. -/
theorem kernelData_of_propertyA (m : MetricSpace G) (hm : IsProperLeftInvariant G m)
    (hA : PropertyA G) : KernelData G := by
  classical
  intro F ε hε
  obtain ⟨hinv, hfin⟩ := hm
  -- a bound for the displacements of `F`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ g ∈ F, dist (g⁻¹ : G) 1 ≤ R := by
    obtain ⟨R, hR⟩ := (F.image fun g => dist (g⁻¹ : G) 1).bddAbove
    exact ⟨R, fun g hg => hR (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨S, μ, hμ0, hμ1, hμS, hμR⟩ := hA (max R 1) (by positivity) (2 * ε) (by positivity)
  have hsupp : ∀ s, (Function.support fun z => √(μ s⁻¹ z)).Finite := fun s =>
    (hfin s⁻¹ S).subset fun z hz => hμS s⁻¹ (by
      intro h0; exact hz (by simp [h0]))
  let ξ : G → G →₀ ℝ := fun s => Finsupp.ofSupportFinite _ (hsupp s)
  have hξ : ∀ s z, ξ s z = √(μ s⁻¹ z) := fun _ _ => rfl
  have hξ0 : ∀ s z, ξ s z ≠ 0 → dist z s⁻¹ ≤ S := fun s z hz =>
    mem_closedBall.1 (hμS s⁻¹ (show μ s⁻¹ z ≠ 0 from fun h0 => hz (by rw [hξ, h0, Real.sqrt_zero])))
  have hμsum : ∀ s, ∀ T : Finset G, (ξ s).support ⊆ T → ∑ z ∈ T, μ s⁻¹ z = 1 := fun s T hT => by
    rw [← (hμ1 s⁻¹).tsum_eq, tsum_eq_sum]
    intro z hz
    have h1 := Finsupp.notMem_support_iff.1 fun h => hz (hT h)
    exact (Real.sqrt_eq_zero (hμ0 _ _)).1 h1
  refine ⟨G, ξ, (hfin 1 (2 * S)).toFinset, fun s => ?_, fun z r s hr hs => ?_, fun g hg s => ?_⟩
  · simp only [hξ, Real.sq_sqrt (hμ0 _ _)]
    exact hμsum s _ (Finset.Subset.refl _)
  · rw [Set.Finite.mem_toFinset, mem_closedBall]
    have h1 := hξ0 r z hr
    have h2 := hξ0 s z hs
    calc dist (r * s⁻¹) 1 = dist (r⁻¹ * (r * s⁻¹)) (r⁻¹ * 1) := (hinv _ _ _).symm
      _ = dist s⁻¹ r⁻¹ := by simp
      _ ≤ dist z s⁻¹ + dist z r⁻¹ := dist_triangle_left _ _ _
      _ ≤ 2 * S := by linarith
  · set T := (ξ (g * s)).support ∪ (ξ s).support
    have hsum : ∑ z ∈ (ξ s).support, ξ (g * s) z * ξ s z = ∑ z ∈ T, ξ (g * s) z * ξ s z :=
      Finset.sum_subset Finset.subset_union_right fun z _ hz => by
        rw [Finsupp.notMem_support_iff.1 hz, mul_zero]
    have h1 := hμsum (g * s) T Finset.subset_union_left
    have h2 := hμsum s T Finset.subset_union_right
    -- `(√a - √b)² ≤ |a - b|`
    have hpt : ∀ z, 0 ≤ μ (g * s)⁻¹ z + μ s⁻¹ z - 2 * (ξ (g * s) z * ξ s z) ∧
        μ (g * s)⁻¹ z + μ s⁻¹ z - 2 * (ξ (g * s) z * ξ s z) ≤ |μ (g * s)⁻¹ z - μ s⁻¹ z| := by
      intro z
      rw [hξ, hξ]
      set a := √(μ (g * s)⁻¹ z)
      set b := √(μ s⁻¹ z)
      have ha : a ^ 2 = μ (g * s)⁻¹ z := Real.sq_sqrt (hμ0 _ _)
      have hb : b ^ 2 = μ s⁻¹ z := Real.sq_sqrt (hμ0 _ _)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      rw [← ha, ← hb]
      refine ⟨by nlinarith [sq_nonneg (a - b)], ?_⟩
      rcases le_total a b with hab | hab
      · rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    have hd : dist ((g * s)⁻¹ : G) s⁻¹ ≤ max R 1 := by
      rw [mul_inv_rev]
      calc dist (s⁻¹ * g⁻¹) s⁻¹ = dist (s⁻¹ * g⁻¹) (s⁻¹ * 1) := by rw [mul_one]
        _ = dist (g⁻¹ : G) 1 := hinv _ _ _
        _ ≤ max R 1 := (hR g hg).trans (le_max_left _ _)
    have h3 : ∑ z ∈ T, |μ (g * s)⁻¹ z - μ s⁻¹ z| < 2 * ε := by
      refine lt_of_le_of_lt (le_of_eq ?_) (hμR _ _ hd)
      symm
      refine tsum_eq_sum fun z hz => ?_
      rw [Finset.mem_union, not_or] at hz
      have e1 := (Real.sqrt_eq_zero (hμ0 _ _)).1 (Finsupp.notMem_support_iff.1 hz.1)
      have e2 := (Real.sqrt_eq_zero (hμ0 _ _)).1 (Finsupp.notMem_support_iff.1 hz.2)
      rw [e1, e2]; simp
    have h4 : ∑ z ∈ T, (μ (g * s)⁻¹ z + μ s⁻¹ z - 2 * (ξ (g * s) z * ξ s z)) =
        2 * (1 - ∑ z ∈ T, ξ (g * s) z * ξ s z) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, ← Finset.mul_sum]; ring
    have h5 := Finset.sum_nonneg fun z (_ : z ∈ T) => (hpt z).1
    have h6 := Finset.sum_le_sum fun z (_ : z ∈ T) => (hpt z).2
    rw [h4] at h5 h6
    rw [hsum, abs_of_nonneg (by linarith)]
    linarith

end Kernels

section Actions

variable {G : Type u} [Group G] {X : Type v} [MetricSpace X] [MulAction G X]
  [IsIsometricSMul G X]

/-- Property A of a net pulls back to each proper left-invariant metric of the group, along
`g ↦` a net point near `g • o`. The net lives in another universe, so the pullback goes through
the pushforward of probabilities directly. -/
theorem propertyA_of_action (hGX : MetricallyProper G X) {b : ℝ} {Z : Set X} (hb : IsNet b Z)
    (hA : PropertyA Z) (o : X) (m : MetricSpace G) (hm : IsProperLeftInvariant G m) :
    PropertyA G := by
  obtain ⟨hinv, hfin⟩ := hm
  choose near hnear using hb.exists_dist_le
  let f : G → Z := fun g => near (g • o)
  have hdisp : ∀ g h : G, dist (g • o) (h • o) = dist o ((g⁻¹ * h) • o) := fun g h => by
    rw [mul_smul, ← dist_smul g⁻¹ (g • o) (h • o), inv_smul_smul]
  have hfd : ∀ g h : G, |dist (f g) (f h) - dist (g • o) (h • o)| ≤ 2 * b := fun g h => by
    have e : dist (f g) (f h) = dist (near (g • o) : X) (near (h • o)) := rfl
    have h1 := hnear (g • o)
    have h2 := hnear (h • o)
    have t1 := dist_triangle4 (near (g • o) : X) (g • o) (h • o) (near (h • o))
    have t2 := dist_triangle4 (g • o) (near (g • o) : X) (near (h • o)) (h • o)
    rw [dist_comm (h • o)] at t1
    rw [dist_comm (g • o) (near (g • o) : X)] at t2
    rw [e, abs_le]; constructor <;> linarith
  refine hA.pullback f (fun R => ?_) fun S => ?_
  · -- bounded group distances give finitely many displacements
    obtain ⟨R', hR'⟩ := ((hfin 1 R).image fun g => dist o (g • o)).bddAbove
    refine ⟨R' + 2 * b, fun g h hgh => ?_⟩
    have h1 : dist o ((g⁻¹ * h) • o) ≤ R' := by
      refine hR' ⟨g⁻¹ * h, ?_, rfl⟩
      rw [mem_closedBall, dist_comm]
      calc dist (1 : G) (g⁻¹ * h) = dist (g * 1) (g * (g⁻¹ * h)) := (hinv _ _ _).symm
        _ = dist g h := by simp
        _ ≤ R := hgh
    have := (abs_le.1 (hfd g h)).2
    rw [hdisp] at this
    linarith
  · obtain ⟨S', hS'⟩ := ((hGX o (S + 2 * b)).image fun g => dist (1 : G) g).bddAbove
    refine ⟨S', fun g h hgh => ?_⟩
    have h1 : dist o ((g⁻¹ * h) • o) ≤ S + 2 * b := by
      have := (abs_le.1 (hfd g h)).1
      rw [hdisp] at this
      linarith
    calc dist g h = dist (g * 1) (g * (g⁻¹ * h)) := by simp
      _ = dist (1 : G) (g⁻¹ * h) := hinv _ _ _
      _ ≤ S' := hS' ⟨g⁻¹ * h, h1, rfl⟩

/-- The two conclusions of Corollary 3.4 from a net with Property A. -/
theorem group_conclusion [Countable G] [Nonempty X] (hGX : MetricallyProper G X) {b : ℝ}
    {Z : Set X} (hb : IsNet b Z) (hA : PropertyA Z) : GroupPropertyA G ∧ ExactGroup.{u, w} G := by
  have o : X := Classical.arbitrary X
  obtain ⟨m, hm⟩ := exists_properLeftInvariant (G := G)
  have h1 : ∀ m : MetricSpace G, IsProperLeftInvariant G m → @PropertyA G m := fun m hm =>
    propertyA_of_action hGX hb hA o m hm
  exact ⟨⟨⟨m, hm⟩, h1⟩, (kernelData_of_propertyA m hm (h1 m hm)).exactGroup⟩

theorem coarselyConvex_action : ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MetricSpace X]
    [Nonempty X] [MulAction G X] [IsIsometricSMul G X], MetricallyProper G X → BoundedGeometry X →
      CoarselyConvex X → GroupPropertyA G ∧ ExactGroup.{u, w} G :=
  fun _ _ _ X _ _ _ _ hGX ⟨b, Z, hb, hZ⟩ hX =>
  group_conclusion hGX hb (theorem_1_1 X hX b Z hb hZ).2.1

end Actions

end PropA
