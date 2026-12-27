import GroupA
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Property A for a group that acts on a tree

`G` acts on a tree with finitely many orbits of vertices, and the vertex stabilizers have
Property A. Then `G` has Property A. The proof glues the measures of the stabilizers along the
geodesics to a root.
-/

open Set Metric

universe u v

namespace PropA

section Measures

variable {G : Type u}

/-- The `ℓ¹` norm, with values in `[0, ∞]`. -/
noncomputable def nrm (f : G → ℝ) : ENNReal := ∑' z, ‖f z‖ₑ

lemma nrm_add (f g : G → ℝ) : nrm (f + g) ≤ nrm f + nrm g := by
  rw [nrm, nrm, nrm, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun z => enorm_add_le _ _

lemma nrm_neg (f : G → ℝ) : nrm (-f) = nrm f := by simp [nrm]

lemma nrm_sub_comm (f g : G → ℝ) : nrm (f - g) = nrm (g - f) := by rw [← nrm_neg, neg_sub]

lemma nrm_smul (c : ℝ) (f : G → ℝ) : nrm (c • f) = ‖c‖ₑ * nrm f := by
  simp [nrm, enorm_mul, ENNReal.tsum_mul_left]

lemma nrm_zero : nrm (0 : G → ℝ) = 0 := by simp [nrm]

lemma nrm_sub_le (f g h : G → ℝ) : nrm (f - h) ≤ nrm (f - g) + nrm (g - h) := by
  have := nrm_add (f - g) (g - h)
  rwa [sub_add_sub_cancel] at this

lemma nrm_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) :
    nrm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add _ _).trans (add_le_add le_rfl ih)

lemma nrm_eq_ofReal {f : G → ℝ} (hf : Summable f) : nrm f = ENNReal.ofReal (∑' z, |f z|) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun z => abs_nonneg _) hf.abs, nrm]
  exact tsum_congr fun z => by rw [← ofReal_norm, Real.norm_eq_abs]

variable [MetricSpace G]

/-- A probability measure with support in the ball of radius `S` at `x`. -/
def Prb (x : G) (S : ℝ) (f : G → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ HasSum f 1 ∧ Function.support f ⊆ closedBall x S

lemma Prb.nrm {x : G} {S : ℝ} {f : G → ℝ} (h : Prb x S f) : nrm f = 1 := by
  have : ∀ z, ‖f z‖ₑ = ENNReal.ofReal (f z) := fun z => by
    rw [← ofReal_norm, Real.norm_of_nonneg (h.1 z)]
  rw [PropA.nrm]
  simp only [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg h.1 h.2.1.summable, h.2.1.tsum_eq, ENNReal.ofReal_one]

lemma Prb.mono {x y : G} {S S' : ℝ} {f : G → ℝ} (h : Prb x S f) (hS : dist x y + S ≤ S') :
    Prb y S' f :=
  ⟨h.1, h.2.1, h.2.2.trans (closedBall_subset_closedBall' (by linarith))⟩

lemma Prb.combine {x : G} {S : ℝ} {f g : G → ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hf : t ≠ 0 → Prb x S f) (hg : t ≠ 1 → Prb x S g) : Prb x S (t • f + (1 - t) • g) := by
  by_cases e0 : t = 0
  · subst e0; simpa using hg zero_ne_one
  by_cases e1 : t = 1
  · subst e1; simpa using hf one_ne_zero
  have a := hf e0; have b := hg e1
  refine ⟨fun z => ?_, ?_, ?_⟩
  · have := a.1 z; have := b.1 z
    show 0 ≤ t * f z + (1 - t) * g z
    have : 0 ≤ 1 - t := by linarith
    positivity
  · have := (a.2.1.mul_left t).add (b.2.1.mul_left (1 - t))
    rw [show t * 1 + (1 - t) * 1 = 1 by ring] at this
    exact this
  · intro z hz
    by_contra hcon
    have h2 : f z = 0 := by by_contra h; exact hcon (a.2.2 h)
    have h3 : g z = 0 := by by_contra h; exact hcon (b.2.2 h)
    exact hz (show t * f z + (1 - t) * g z = 0 by rw [h2, h3]; ring)

/-- An average of probability measures. -/
lemma Prb.average {x : G} {S : ℝ} {n : ℕ} (hn : 0 < n) {f : ℕ → G → ℝ}
    (h : ∀ i < n, Prb x S (f i)) : Prb x S ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun z => ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi => (h i (Finset.mem_range.1 hi)).1 z)
  · have h1 : HasSum (fun z => ∑ i ∈ Finset.range n, f i z) (∑ i ∈ Finset.range n, (1 : ℝ)) :=
      hasSum_sum fun i hi => (h i (Finset.mem_range.1 hi)).2.1
    have h2 := h1.mul_left (n : ℝ)⁻¹
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    rw [inv_mul_cancel₀ hn'.ne'] at h2
    convert h2 using 1
    ext z; simp
  · intro z hz
    by_contra hcon
    refine hz ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun i hi => ?_, mul_zero]
    by_contra h'
    exact hcon ((h i (Finset.mem_range.1 hi)).2.2 h')

/-- Measures on the set `Y` with the parameters `R`, `ε`, `S` of Property A. -/
def AF (R : ℝ) (ε : ENNReal) (S : ℝ) (Y : Set G) : Prop :=
  ∃ η : G → G → ℝ, (∀ x ∈ Y, Prb x S (η x)) ∧
    ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ R → nrm (η x - η y) ≤ ε

/-- Property A of a subset. -/
def AOn (Y : Set G) : Prop := ∀ R : ℝ, 0 < R → ∀ ε : ENNReal, 0 < ε → ∃ S, AF R ε S Y

lemma AF.mono {R : ℝ} {ε : ENNReal} {S S' : ℝ} {Y Y' : Set G} (h : AF R ε S Y) (hY : Y' ⊆ Y)
    (hS : S ≤ S') : AF R ε S' Y' := by
  obtain ⟨η, h1, h2⟩ := h
  exact ⟨η, fun x hx => (h1 x (hY hx)).mono (by simpa using hS), fun x hx y hy =>
    h2 x (hY hx) y (hY hy)⟩

lemma AOn.mono {Y Y' : Set G} (h : AOn Y) (hY : Y' ⊆ Y) : AOn Y' := fun R hR ε hε => by
  obtain ⟨S, hS⟩ := h R hR ε hε
  exact ⟨S, hS.mono hY le_rfl⟩

/-- Property A passes to neighbourhoods. -/
lemma AOn.nhd {Y Y' : Set G} (h : AOn Y) {L : ℝ} (hL : 0 ≤ L) (hY : ∀ x ∈ Y', ∃ y ∈ Y, dist x y ≤ L) :
    AOn Y' := by
  classical
  intro R hR ε hε
  obtain ⟨S, η, h1, h2⟩ := h (R + 2 * L) (by linarith) ε hε
  choose! f hf hf' using hY
  refine ⟨L + S, fun x => η (f x), fun x hx => (h1 _ (hf x hx)).mono ?_, fun x hx y hy hxy => ?_⟩
  · rw [dist_comm]; linarith [hf' x hx]
  · refine h2 _ (hf x hx) _ (hf y hy) ?_
    have a1 := dist_triangle4 (f x) x y (f y)
    have a2 := hf' x hx
    have a3 := hf' y hy
    rw [dist_comm] at a2
    linarith

/-- A set has Property A if, at each scale, this holds up to a set with Property A. -/
lemma AOn.step {Y : Set G}
    (h : ∀ R : ℝ, 0 < R → ∀ ε : ENNReal, 0 < ε → ∃ Q : Set G, AOn Q ∧ ∃ S, AF R ε S (Y \ Q)) :
    AOn Y := by
  intro R hR ε hε
  -- a real number below `ε / 6`
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * 4 ≤ ε := by
    by_cases ht : ε = ⊤
    · exact ⟨1, one_pos, by rw [ht]; exact le_top⟩
    · have h0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
      refine ⟨ε.toReal / 4, by positivity, ?_⟩
      rw [show (4 : ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by positivity)]
      rw [div_mul_cancel₀ _ (by norm_num), ENNReal.ofReal_toReal ht]
  have hδ' : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ0
  obtain ⟨Q, hQ, S₂, β, b1, b2⟩ := h R hR _ hδ'
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · refine ⟨S₂, β, fun x hx => b1 x ⟨hx, notMem_empty x⟩, fun x hx y hy hxy =>
      (b2 x ⟨hx, notMem_empty x⟩ y ⟨hy, notMem_empty y⟩ hxy).trans (le_trans ?_ hδ)⟩
    nth_rewrite 1 [← mul_one (ENNReal.ofReal δ)]
    gcongr; norm_num
  set L := R / δ with hL
  have hL0 : 0 < L := by positivity
  -- the cut-off function
  set ψ : G → ℝ := fun x => max (1 - infDist x Q / L) 0 with hψ
  have p0 : ∀ x, 0 ≤ ψ x := fun x => le_max_right _ _
  have p1 : ∀ x, ψ x ≤ 1 := fun x => max_le (by
    have : 0 ≤ infDist x Q / L := div_nonneg infDist_nonneg hL0.le
    linarith) zero_le_one
  have p2 : ∀ x y, dist x y ≤ R → |ψ x - ψ y| ≤ δ := fun x y hxy => by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h1 : |infDist y Q - infDist x Q| ≤ R := by
      rw [abs_le]
      have := infDist_le_infDist_add_dist (s := Q) (x := x) (y := y)
      have := infDist_le_infDist_add_dist (s := Q) (x := y) (y := x)
      rw [dist_comm y x] at this
      constructor <;> linarith
    have h2 : 1 - infDist x Q / L - (1 - infDist y Q / L) = (infDist y Q - infDist x Q) / L := by
      ring
    rw [h2, abs_div, abs_of_pos hL0, div_le_iff₀ hL0, hL, mul_div_cancel₀ _ hδ0.ne']
    exact h1
  have p3 : ∀ x, ψ x ≠ 0 → ∃ y ∈ Q, dist x y ≤ L := fun x hx => by
    have h1 : infDist x Q < L := by
      by_contra hcon
      refine hx (max_eq_right ?_)
      have : 1 ≤ infDist x Q / L := (one_le_div hL0).2 (not_lt.1 hcon)
      linarith
    obtain ⟨y, hy, h2⟩ := (infDist_lt_iff hQne).1 h1
    exact ⟨y, hy, h2.le⟩
  have p4 : ∀ x, ψ x ≠ 1 → x ∉ Q := fun x hx hxQ => hx (by
    simp [hψ, infDist_zero_of_mem hxQ])
  have hN : AOn {x | ψ x ≠ 0} := hQ.nhd hL0.le p3
  obtain ⟨S₁, α, a1, a2⟩ := hN R hR _ hδ'
  set S := max S₁ S₂
  have a1' : ∀ x, ψ x ≠ 0 → Prb x S (α x) := fun x hx =>
    (a1 x hx).mono (by simp [S])
  have b1' : ∀ x ∈ Y, ψ x ≠ 1 → Prb x S (β x) := fun x hx hx' =>
    (b1 x ⟨hx, p4 x hx'⟩).mono (by simp [S])
  refine ⟨S, fun x => ψ x • α x + (1 - ψ x) • β x, fun x hx =>
    Prb.combine (p0 x) (p1 x) (a1' x) (b1' x hx), fun x hx y hy hxy => ?_⟩
  -- the general estimate for one summand
  have key : ∀ (s t : ℝ) (f g : G → ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |s - t| ≤ δ →
      (s ≠ 0 → nrm f = 1) → (t ≠ 0 → nrm g = 1) →
      (s ≠ 0 → t ≠ 0 → nrm (f - g) ≤ ENNReal.ofReal δ) →
        nrm (s • f - t • g) ≤ ENNReal.ofReal δ * 2 := by
    intro s t f g hs hs1 ht ht1 hst hf hg hfg
    have e1 : ‖s - t‖ₑ ≤ ENNReal.ofReal δ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hst
    by_cases s0 : s = 0
    · subst s0
      by_cases t0 : t = 0
      · subst t0; simp [nrm_zero]
      · rw [zero_smul, zero_sub, nrm_neg, nrm_smul, hg t0, mul_one]
        rw [zero_sub, enorm_neg] at e1
        exact e1.trans (by rw [mul_two]; exact le_self_add)
    · by_cases t0 : t = 0
      · subst t0
        rw [zero_smul, sub_zero, nrm_smul, hf s0, mul_one]
        rw [sub_zero] at e1
        exact e1.trans (by rw [mul_two]; exact le_self_add)
      · have e : s • f - t • g = (s - t) • f + t • (f - g) := by module
        rw [e, mul_two]
        refine (nrm_add _ _).trans (add_le_add ?_ ?_)
        · rw [nrm_smul, hf s0, mul_one]; exact e1
        · rw [nrm_smul]
          have : ‖t‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Real.norm_of_nonneg ht]
            exact ENNReal.ofReal_le_one.2 ht1
          exact (mul_le_mul' this (hfg s0 t0)).trans (one_mul _).le
  have e : (ψ x • α x + (1 - ψ x) • β x) - (ψ y • α y + (1 - ψ y) • β y) =
      (ψ x • α x - ψ y • α y) + ((1 - ψ x) • β x - (1 - ψ y) • β y) := by module
  show nrm ((ψ x • α x + (1 - ψ x) • β x) - (ψ y • α y + (1 - ψ y) • β y)) ≤ ε
  rw [e]
  refine ((nrm_add _ _).trans (add_le_add (key _ _ _ _ (p0 x) (p1 x) (p0 y) (p1 y) (p2 x y hxy)
    (fun h => (a1' x h).nrm) (fun h => (a1' y h).nrm) fun h h' => a2 x h y h' hxy)
    (key _ _ _ _ (by linarith [p1 x]) (by linarith [p0 x]) (by linarith [p1 y]) (by linarith [p0 y])
      ?_ (fun h => (b1' x hx fun h' => h (by linarith)).nrm)
      (fun h => (b1' y hy fun h' => h (by linarith)).nrm) fun h h' =>
        b2 x ⟨hx, p4 x fun h'' => h (by linarith)⟩ y ⟨hy, p4 y fun h'' => h' (by linarith)⟩
          hxy))).trans (le_trans (le_of_eq ?_) hδ)
  · rw [show 1 - ψ x - (1 - ψ y) = -(ψ x - ψ y) by ring, abs_neg]; exact p2 x y hxy
  · rw [← mul_add]; norm_num

lemma AOn.empty : AOn (∅ : Set G) := fun _ _ _ _ => ⟨0, fun _ => 0, by simp, by simp⟩

lemma AOn.union {Y Y' : Set G} (h : AOn Y) (h' : AOn Y') : AOn (Y ∪ Y') :=
  AOn.step fun R hR ε hε => ⟨Y, h, by
    obtain ⟨S, hS⟩ := h' R hR ε hε
    exact ⟨S, hS.mono (fun x hx => hx.1.resolve_left hx.2) le_rfl⟩⟩

lemma AOn.biUnion {ι : Type*} (s : Finset ι) (Y : ι → Set G) (h : ∀ i ∈ s, AOn (Y i)) :
    AOn (⋃ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AOn.empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aOn_univ_iff : AOn (univ : Set G) ↔ PropertyA G := by
  constructor
  · intro h R hR ε hε
    obtain ⟨S, η, h1, h2⟩ := h R hR (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (by linarith))
    refine ⟨S, η, fun x => (h1 x trivial).1, fun x => (h1 x trivial).2.1,
      fun x => (h1 x trivial).2.2, fun x y hxy => ?_⟩
    have h3 := h2 x trivial y trivial hxy
    have hs : Summable (η x - η y) := (h1 x trivial).2.1.summable.sub (h1 y trivial).2.1.summable
    rw [nrm_eq_ofReal hs, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
    exact lt_of_le_of_lt h3 (by linarith)
  · intro h R hR ε hε
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      by_cases ht : ε = ⊤
      · exact ⟨1, one_pos, by rw [ht]; exact le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' ht, by rw [ENNReal.ofReal_toReal ht]⟩
    obtain ⟨S, η, h1, h2, h3, h4⟩ := h R hR δ hδ0
    refine ⟨S, η, fun x _ => ⟨h1 x, h2 x, h3 x⟩, fun x _ y _ hxy => le_trans ?_ hδ⟩
    have hs : Summable (η x - η y) := (h2 x).summable.sub (h2 y).summable
    rw [nrm_eq_ofReal hs]
    exact ENNReal.ofReal_le_ofReal (h4 x y hxy).le

end Measures

/-! ### Trees -/

section Tree

variable {V : Type v}

/-- A parent function with root `r`: each edge joins a vertex to its parent. A connected graph with
such a function is a tree. -/
structure ParentFn (T : SimpleGraph V) (r : V) where
  p : V → V
  root : p r = r
  step : ∀ a, a ≠ r → T.Adj a (p a)
  edge : ∀ a b, T.Adj a b → p a = b ∨ p b = a

/-- The distance is at most `n`. -/
def Near (T : SimpleGraph V) (n : ℕ) (a b : V) : Prop := ∃ w : T.Walk a b, w.length ≤ n

lemma Near.symm {T : SimpleGraph V} {n : ℕ} {a b : V} (h : Near T n a b) : Near T n b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

lemma Near.trans {T : SimpleGraph V} {m n : ℕ} {a b c : V} (h : Near T m a b) (h' : Near T n b c) :
    Near T (m + n) a c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

lemma Near.mono {T : SimpleGraph V} {m n : ℕ} {a b : V} (h : Near T m a b) (hmn : m ≤ n) :
    Near T n a b := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans hmn⟩

namespace ParentFn

variable {T : SimpleGraph V} {r : V} (P : ParentFn T r)

lemma iter_root (n : ℕ) : P.p^[n] r = r := Function.iterate_fixed P.root n

lemma iter_le {a : V} {m n : ℕ} (hmn : m ≤ n) (h : P.p^[m] a = r) : P.p^[n] a = r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [Function.iterate_add_apply, h, P.iter_root]

lemma iter_of_near {n : ℕ} {a : V} (h : Near T n a r) : P.p^[n] a = r := by
  obtain ⟨w, hw⟩ := h
  refine P.iter_le hw ?_
  clear hw
  suffices h : ∀ (a b : V) (w : T.Walk a b), b = r → P.p^[w.length] a = r from h a r w rfl
  intro a b w
  induction w with
  | nil => intro h; exact h
  | @cons a c b hac w ih =>
    intro hb
    have h1 := ih hb
    rw [SimpleGraph.Walk.length_cons]
    rcases P.edge a c hac with h | h
    · rw [Function.iterate_succ_apply, h, h1]
    · rw [← h, ← Function.iterate_succ_apply]
      exact P.iter_le (by omega) h1

lemma near_iter (a : V) (n : ℕ) : Near T n a (P.p^[n] a) := by
  induction n with
  | zero => exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : P.p^[n] a = r
    · have e : P.p (P.p^[n] a) = P.p^[n] a := by rw [h, P.root]
      rw [e]; exact ih.mono (by omega)
    · obtain ⟨w, hw⟩ := ih
      exact ⟨w.concat (P.step _ h), by rw [SimpleGraph.Walk.length_concat]; omega⟩

/-- `c` is the last vertex before the root on the way from `a`. -/
def Br (a c : V) : Prop := c ≠ r ∧ P.p c = r ∧ ∃ k, P.p^[k] a = c

variable {P}

lemma Br.unique {a c c' : V} (h : P.Br a c) (h' : P.Br a c') : c = c' := by
  obtain ⟨h1, h2, k, h3⟩ := h
  obtain ⟨h1', h2', k', h3'⟩ := h'
  have e : P.p^[k + 1] a = r := by rw [Function.iterate_succ_apply', h3, h2]
  have e' : P.p^[k' + 1] a = r := by rw [Function.iterate_succ_apply', h3', h2']
  rcases lt_trichotomy k k' with h | h | h
  · exact (h1' (by rw [← h3']; exact P.iter_le h e)).elim
  · rw [← h3, ← h3', h]
  · exact (h1 (by rw [← h3]; exact P.iter_le h e')).elim

lemma Br.near {a c : V} (h : P.Br a c) {n : ℕ} (hn : Near T (n + 1) a r) : Near T n a c := by
  obtain ⟨h1, -, k, rfl⟩ := h
  refine (P.near_iter a k).mono ?_
  by_contra hcon
  exact h1 (P.iter_le (by omega) (P.iter_of_near hn))

variable (P)

lemma exists_br {a : V} (ha : a ≠ r) {n : ℕ} (hn : Near T n a r) : ∃ c, P.Br a c := by
  classical
  have hex : ∃ n, P.p^[n] a = r := ⟨n, P.iter_of_near hn⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => ha (by
    have := Nat.find_spec hex
    rwa [h] at this)
  refine ⟨P.p^[k] a, Nat.find_min hex (by omega), ?_, k, rfl⟩
  rw [← Function.iterate_succ_apply' P.p, ← Nat.succ_eq_add_one] at *
  have := Nat.find_spec hex
  rwa [hk] at this

variable {P}

/-- The branch is constant along a walk that avoids the root. -/
lemma Br.of_walk {a b c : V} (w : T.Walk a b) (hw : r ∉ w.support) (h : P.Br b c) : P.Br a c := by
  induction w with
  | nil => exact h
  | @cons a d b had w ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
    obtain ⟨h1, h2, k, h3⟩ := ih hw.2 h
    refine ⟨h1, h2, ?_⟩
    rcases P.edge a d had with e | e
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply, e, h3]⟩
    · rcases k with _ | k
      · -- `d = c`, so `a` is the root
        have : d = c := h3
        rw [this, h2] at e
        exact (hw.1 e).elim
      · exact ⟨k, by rw [Function.iterate_succ_apply, e] at h3; exact h3⟩

end ParentFn

/-! ### Groups that act on trees -/

variable {G : Type u} [Group G] [MetricSpace G] [MulAction G V]

/-- Left translates keep the parameters. -/
lemma AF.smul (hm : ∀ g x y : G, dist (g * x) (g * y) = dist x y) {R : ℝ} {ε : ENNReal} {S : ℝ}
    {Y Y' : Set G} (h : AF R ε S Y) (g : G) (hY : ∀ x ∈ Y', g * x ∈ Y) : AF R ε S Y' := by
  obtain ⟨η, h1, h2⟩ := h
  have hN : ∀ f : G → ℝ, nrm (fun z => f (g * z)) = nrm f := fun f =>
    (Equiv.mulLeft g).tsum_eq fun z => ‖f z‖ₑ
  refine ⟨fun x z => η (g * x) (g * z), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h1 _ (hY x hx)
    refine ⟨fun z => a1 _, (Equiv.mulLeft g).hasSum_iff.2 a2, fun z hz => ?_⟩
    have := a3 hz
    rwa [mem_closedBall, hm] at this
  · have := h2 _ (hY x hx) _ (hY y hy) (by rwa [hm])
    rw [← hN] at this
    exact this

variable {T : SimpleGraph V}

/-- Property A of a group from an action on a tree. -/
theorem propertyA_of_tree (hm : IsProperLeftInvariant G ‹_›)
    (hT : ∀ (g : G) (a b : V), T.Adj a b → T.Adj (g • a) (g • b))
    (hc : ∀ a b : V, ∃ n, Near T n a b) (P : ∀ r, Nonempty (ParentFn T r))
    {F : Finset V} (hF : ∀ v, ∃ w ∈ F, ∃ g : G, v = g • w) (hne : F.Nonempty)
    (hA : ∀ w ∈ F, AOn {x : G | x • w = w}) : PropertyA G := by
  classical
  obtain ⟨hinv, hprop⟩ := hm
  have hg : ∀ (g : G) (n : ℕ) (a b : V), Near T n a b → Near T n (g • a) (g • b) := by
    rintro g n a b ⟨w, hw⟩
    let f : T →g T := ⟨(g • ·), fun h => hT g _ _ h⟩
    exact ⟨w.map f, by rwa [SimpleGraph.Walk.length_map]⟩
  -- the sets of elements that take one vertex to another
  have hZ : ∀ u v : V, AOn {x : G | x • u = v} := by
    intro u v
    obtain ⟨w, hw, g, rfl⟩ := hF u
    by_cases hex : ∃ k : G, k • g • w = v
    · obtain ⟨k, hk⟩ := hex
      -- `x ↦ (k g)⁻¹ x g` goes to the stabilizer
      have h1 : AOn {x : G | x • w = v} := fun R hR ε hε => by
        obtain ⟨S, hS⟩ := hA w hw R hR ε hε
        refine ⟨S, hS.smul hinv (k * g)⁻¹ fun x hx => ?_⟩
        show ((k * g)⁻¹ * x) • w = w
        have hx' : x • w = v := hx
        rw [mul_smul, hx', ← hk, inv_smul_eq_iff, mul_smul]
      refine h1.nhd (L := dist (1 : G) g) dist_nonneg fun x hx => ⟨x * g, ?_, ?_⟩
      · show (x * g) • w = v
        rw [mul_smul]; exact hx
      · nth_rewrite 1 [← mul_one x]
        rw [hinv]
    · convert AOn.empty
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hex ⟨x, h⟩
  -- the elements that move `u` to a vertex within `n` of `v`
  have hY : ∀ n : ℕ, ∀ u v : V, AOn {x : G | Near T n (x • u) v} := by
    intro n
    induction n with
    | zero =>
      intro u v
      refine (hZ u v).mono ?_
      rintro x ⟨w, hw⟩
      exact SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hw)
    | succ n ih =>
      intro u v
      obtain ⟨P⟩ := P v
      refine AOn.step fun R hR ε hε => ?_
      -- uniform measures for all targets
      have h1 : ∃ S, ∀ c : V, AF R ε S {x : G | Near T n (x • u) c} := by
        choose! S hS using fun w (_ : w ∈ F) => ih u w R hR ε hε
        refine ⟨F.sup' hne S, fun c => ?_⟩
        obtain ⟨w, hw, g, rfl⟩ := hF c
        refine ((hS w hw).mono subset_rfl (Finset.le_sup' S hw)).smul hinv g⁻¹ fun x hx => ?_
        have := hg g⁻¹ _ _ _ hx
        rwa [inv_smul_smul, ← mul_smul] at this
      obtain ⟨S, hS⟩ := h1
      choose η hη1 hη2 using hS
      -- walks from `u` to the translates of `u` by short elements
      choose N w hw using fun s : G => hc u (s • u)
      have hfin : (closedBall (1 : G) R).Finite := hprop 1 R
      let U : Finset V := hfin.toFinset.biUnion fun s => (w s).support.toFinset
      refine ⟨⋃ u' ∈ U, {x : G | x • u' = v}, AOn.biUnion U _ fun u' _ => hZ u' v, S, ?_⟩
      have hbr : ∀ x : G, Near T (n + 1) (x • u) v → x ∉ (⋃ u' ∈ U, {x : G | x • u' = v}) →
          ∃ c, P.Br (x • u) c := by
        intro x hx hxU
        refine P.exists_br (fun h => hxU ?_) hx
        refine mem_biUnion (x := u) ?_ h
        refine Finset.mem_biUnion.2 ⟨1, hfin.mem_toFinset.2 (mem_closedBall_self hR.le), ?_⟩
        exact List.mem_toFinset.2 (SimpleGraph.Walk.start_mem_support _)
      have : Nonempty V := ⟨u⟩
      choose! c hc' using hbr
      refine ⟨fun x => η (c x) x, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · exact hη1 _ x ((hc' x hx.1 hx.2).near hx.1)
      · have e : c x = c y := by
          refine (hc' x hx.1 hx.2).unique ?_
          -- the translated walk avoids the root
          let f : T →g T := ⟨(x • ·), fun h => hT x _ _ h⟩
          have hs : x⁻¹ * y ∈ closedBall (1 : G) R := by
            rw [mem_closedBall, dist_comm, ← hinv x, mul_one, mul_inv_cancel_left]; exact hxy
          have hend : f ((x⁻¹ * y) • u) = y • u := by
            show x • (x⁻¹ * y) • u = y • u
            rw [← mul_smul, mul_inv_cancel_left]
          have hw' : ∃ w' : T.Walk (x • u) (y • u), v ∉ w'.support := by
            refine ⟨((w (x⁻¹ * y)).map f).copy rfl hend, ?_⟩
            rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
            rintro ⟨u', hu', h⟩
            exact hx.2 (mem_biUnion (x := u') (Finset.mem_biUnion.2
              ⟨_, hfin.mem_toFinset.2 hs, List.mem_toFinset.2 hu'⟩) h)
          obtain ⟨w', hw'⟩ := hw'
          exact (hc' y hy.1 hy.2).of_walk w' hw'
        show nrm (η (c x) x - η (c y) y) ≤ ε
        have h1 := (hc' x hx.1 hx.2).near hx.1
        have h2 := (hc' y hy.1 hy.2).near hy.1
        rw [← e] at h2 ⊢
        exact hη2 _ x h1 y h2 hxy
  -- the averages along the way to a root
  rw [← aOn_univ_iff]
  intro R hR ε hε
  obtain ⟨o, ho⟩ := hne
  obtain ⟨P⟩ := P o
  choose N w hw using fun s : G => hc o (s • o)
  have hfin : (closedBall (1 : G) R).Finite := hprop 1 R
  set D := hfin.toFinset.sup N with hD
  -- the scale of the average
  obtain ⟨n, hn, hnε⟩ : ∃ n : ℕ, 0 < n ∧ ENNReal.ofReal ((n : ℝ)⁻¹ * 2) * D ≤ ε / 2 := by
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε / 2 := by
      by_cases ht : ε / 2 = ⊤
      · exact ⟨1, one_pos, by rw [ht]; exact le_top⟩
      · exact ⟨(ε / 2).toReal, ENNReal.toReal_pos (ENNReal.half_pos hε.ne').ne' ht, by
          rw [ENNReal.ofReal_toReal ht]⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * D / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    refine ⟨n, by exact_mod_cast hn0, le_trans ?_ hδ⟩
    rw [← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_lt_iff₀ hδ0] at hn
    rw [mul_assoc, inv_mul_le_iff₀ hn0]; exact hn.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- uniform measures
  have h1 : ∃ S, ∀ c : V, AF R (ε / 2) S {x : G | Near T (D + n) (x • o) c} := by
    choose! S hS using fun w (_ : w ∈ F) => hY (D + n) o w R hR (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨F.sup' ⟨o, ho⟩ S, fun c => ?_⟩
    obtain ⟨w, hw, g, rfl⟩ := hF c
    refine ((hS w hw).mono subset_rfl (Finset.le_sup' S hw)).smul hinv g⁻¹ fun x hx => ?_
    have := hg g⁻¹ _ _ _ hx
    rwa [inv_smul_smul, ← mul_smul] at this
  obtain ⟨S, hS⟩ := h1
  choose η hη1 hη2 using hS
  let A : V → G → G → ℝ := fun a x => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, η (P.p^[i] a) x
  have hAP : ∀ a x, Near T D (x • o) a → Prb x S (A a x) := fun a x hax =>
    Prb.average hn fun i hi => hη1 _ x ((hax.trans (P.near_iter a i)).mono (by omega))
  -- one step along an edge changes the average by at most `2 / n`
  have hstep : ∀ a x, Near T D (x • o) a → Near T D (x • o) (P.p a) →
      nrm (A a x - A (P.p a) x) ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * 2) := by
    intro a x h1 h2
    have e : A a x - A (P.p a) x = (n : ℝ)⁻¹ • (η a x - η (P.p^[n] a) x) := by
      show (n : ℝ)⁻¹ • _ - (n : ℝ)⁻¹ • _ = _
      rw [← smul_sub]
      congr 1
      have e1 : ∀ i, η (P.p^[i] (P.p a)) x = η (P.p^[i + 1] a) x := fun i => by
        rw [Function.iterate_succ_apply]
      simp only [e1]
      have := Finset.sum_range_succ (fun i => η (P.p^[i] a) x) n
      rw [Finset.sum_range_succ'] at this
      rw [sub_eq_sub_iff_add_eq_add, ← this, Function.iterate_zero, id]
      abel
    have n1 := (hη1 a x (h1.mono (by omega))).nrm
    have n2 := (hη1 _ x (h1.trans (P.near_iter a n))).nrm
    rw [e, nrm_smul, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (le_of_eq ?_) ?_
    · rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    · rw [sub_eq_add_neg]
      refine (nrm_add _ _).trans ?_
      rw [nrm_neg, n1, n2]; norm_num
  -- along a walk
  have hwalk : ∀ x : G, ∀ a b : V, ∀ w : T.Walk a b, (∀ c ∈ w.support, Near T D (x • o) c) →
      nrm (A a x - A b x) ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * 2) * w.length := by
    intro x a b w
    induction w with
    | nil => intro _; simp [nrm_zero]
    | @cons a c b hac w ih =>
      intro hs
      have h1 := hs a (by simp)
      have h2 := hs c (by simp)
      have h3 := ih fun d hd => hs d (by simp [hd])
      have h4 : nrm (A a x - A c x) ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * 2) := by
        rcases P.edge a c hac with e | e
        · rw [← e]; exact hstep a x h1 (by rwa [e])
        · rw [← e, nrm_sub_comm]; exact hstep c x h2 (by rwa [e])
      refine (nrm_sub_le _ (A c x) _).trans ((add_le_add h4 h3).trans (le_of_eq ?_))
      rw [SimpleGraph.Walk.length_cons]; push_cast; ring
  refine ⟨S, fun x => A (x • o) x, fun x _ => hAP _ x ⟨.nil, Nat.zero_le _⟩, fun x _ y _ hxy => ?_⟩
  have hs : x⁻¹ * y ∈ closedBall (1 : G) R := by
    rw [mem_closedBall, dist_comm, ← hinv x, mul_one, mul_inv_cancel_left]; exact hxy
  have hND : N (x⁻¹ * y) ≤ D := Finset.le_sup (f := N) (hfin.mem_toFinset.2 hs)
  let f : T →g T := ⟨(x • ·), fun h => hT x _ _ h⟩
  have hend : f ((x⁻¹ * y) • o) = y • o := by
    show x • (x⁻¹ * y) • o = y • o
    rw [← mul_smul, mul_inv_cancel_left]
  let w' : T.Walk (x • o) (y • o) := ((w (x⁻¹ * y)).map f).copy rfl hend
  have hl : w'.length ≤ D := by
    show (((w (x⁻¹ * y)).map f).copy rfl hend).length ≤ D
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
    exact (hw _).trans hND
  have hsup : ∀ c ∈ w'.support, Near T D (x • o) c := fun c hc =>
    ⟨w'.takeUntil c hc, (w'.length_takeUntil_le_length hc).trans hl⟩
  have h1 := hwalk x _ _ w' hsup
  have hxyD : Near T D (x • o) (y • o) := ⟨w', hl⟩
  -- the same average for `x` and `y`
  have h2 : nrm (A (y • o) x - A (y • o) y) ≤ ε / 2 := by
    show nrm ((n : ℝ)⁻¹ • _ - (n : ℝ)⁻¹ • _) ≤ _
    rw [← smul_sub, ← Finset.sum_sub_distrib, nrm_smul]
    have h3 : ∀ i ∈ Finset.range n, nrm (η (P.p^[i] (y • o)) x - η (P.p^[i] (y • o)) y) ≤ ε / 2 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have h4 := P.near_iter (y • o) i
      exact hη2 _ x ((hxyD.trans h4).mono (by omega)) y (h4.mono (by omega)) hxy
    refine (mul_le_mul' le_rfl ((nrm_sum _ _).trans (Finset.sum_le_card_nsmul _ _ _ h3))).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    refine (mul_le_mul' (le_of_eq ?_) le_rfl).trans (one_mul _).le
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hn'.ne', ENNReal.ofReal_one]
  refine (nrm_sub_le _ (A (y • o) x) _).trans ((add_le_add (h1.trans ?_) h2).trans
    (ENNReal.add_halves ε).le)
  refine le_trans ?_ hnε
  gcongr

end Tree

end PropA
