import BoundedAges

/-!
# Ordered-Age Weights and Gap Upper-Deviation Bound (`paper/long-ages.tex`, Subsections 3.1–3.2)

Proves:
1. Combinatorial bounds on ordered-age sums over `OrderedAbove r n`:
   `S(n)^r - r^2 f(n+1) S(n)^{r-1} ≤ r! * W(r, n) ≤ S(n)^r`, plus the oldest-age slice bound
   for `v 0 > K * n`.
2. Asymptotic tail sum `∑_{i > n} F(a * i) / H(n) → a^(-α) / (α - 1)` via Potter domination + DCT.
3. Exact ordered-age weight asymptotic `\eqref{eq:weight}`:
   `F(a n) * W(m - 1, n) / (H(n)^m / n) → b_m * a^(-m α)`.
4. Uniform `i_1 > K n` tail gain `O_δ(K^(-(α-1)/2) * H(n)^m / n)` for `K ≥ 2` and large `n`.
5. Tail-weight summation `∑_{n > y} H(n)^j / n = O(H(y)^j)` for any `j ≥ 1`.
6. Positive-gap upper-deviation bound: for any `ε > 0`,
   `μ {ω | (1 + ε) * n < ∑_{a ∈ [-n, 0)} A a ω} = O_ε(H(n))`.
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section OrderedAgeWeights

/-- Strictly decreasing `r`-tuples of natural numbers strictly above `n`. -/
abbrev OrderedAbove (r n : ℕ) : Type :=
  {v : Fin r → ℕ // StrictAnti v ∧ ∀ j : Fin r, n < v j}

private lemma summable_prod_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) ∧
    (∑' p : α × β, f p.1 * g p.2) = (∑' a : α, f a) * (∑' b : β, g b) := by
  have hsum : Summable (fun p : α × β => f p.1 * g p.2) := by
    refine summable_of_sum_le (c := (∑' a, f a) * (∑' b, g b))
      (fun p => mul_nonneg (hf_nn p.1) (hg_nn p.2)) (fun s => ?_)
    classical
    have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc ∑ p ∈ s, f p.1 * g p.2
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hf_nn p.1) (hg_nn p.2)
      _ = (∑ a ∈ s.image Prod.fst, f a) * (∑ b ∈ s.image Prod.snd, g b) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
      _ ≤ (∑' a, f a) * (∑' b, g b) :=
          mul_le_mul (hf.sum_le_tsum _ fun a _ => hf_nn a)
            (hg.sum_le_tsum _ fun b _ => hg_nn b)
            (Finset.sum_nonneg fun b _ => hg_nn b) (tsum_nonneg hf_nn)
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' (fun a => hg.mul_left (f a))]
  simp_rw [tsum_mul_left, tsum_mul_right]

private lemma tsum_comp_le_tsum_of_inj {α β : Type*} {f : β → ℝ} {φ : α → β}
    (hf : Summable f) (hf_nn : ∀ b, 0 ≤ f b) (hφ : Function.Injective φ) :
    (∑' a : α, f (φ a)) ≤ ∑' b : β, f b := by
  have hcomp := hf.comp_injective hφ
  refine le_of_tendsto hcomp.hasSum (Filter.Eventually.of_forall fun s => ?_)
  classical
  have himg : ∑ a ∈ s, f (φ a) = ∑ b ∈ s.image φ, f b :=
    (Finset.sum_image (fun a _ b _ h => hφ h)).symm
  dsimp only [Function.comp_def]
  rw [himg]
  exact hf.sum_le_tsum _ fun b _ => hf_nn b

private lemma tsum_indicator_range_eq' {α β : Type*} {f : β → ℝ} {φ : α → β}
    (hφ : Function.Injective φ) :
    (∑' b : β, Set.indicator (Set.range φ) f b) = ∑' a : α, f (φ a) := by
  rw [← tsum_subtype (Set.range φ) f]
  exact ((Equiv.ofInjective φ hφ).tsum_eq (fun x : Set.range φ => f x.1)).symm

private lemma summable_of_ofReal_tsum_lt_top {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hlt : (∑' n : ℕ, ENNReal.ofReal (f n)) < ∞) : Summable f := by
  refine summable_of_sum_le hf_nn (c := (∑' n : ℕ, ENNReal.ofReal (f n)).toReal) fun s => ?_
  have h1 : (∑ n ∈ s, ENNReal.ofReal (f n)) ≤ ∑' n : ℕ, ENNReal.ofReal (f n) := ENNReal.sum_le_tsum s
  have h2 := ENNReal.toReal_mono hlt.ne h1
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hf_nn n),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ => hf_nn n)] at h2

/-- Product of `f` over a tuple in `Fin r → ℕ` shifted above `n`. -/
lemma summable_fin_pi_prod {r : ℕ} {g : ℕ → ℝ} (hg_nn : ∀ d, 0 ≤ g d) (hg_sum : Summable g) :
    Summable (fun w : Fin r → ℕ => ∏ j : Fin r, g (w j)) ∧
    (∑' w : Fin r → ℕ, ∏ j : Fin r, g (w j)) = (∑' d : ℕ, g d) ^ r := by
  induction r with
  | zero =>
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    rw [tsum_fintype]
    simp
  | succ r ih =>
    rcases ih with ⟨hsum_r, hval_r⟩
    let e : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) :=
      { toFun := fun w => (w 0, fun j => w j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by ext j; refine Fin.cases rfl (fun _ => rfl) j
        right_inv := fun p => by ext <;> rfl }
    have hprod_eq : ∀ p : ℕ × (Fin r → ℕ),
        (∏ j : Fin (r + 1), g (e.symm p j)) = g p.1 * ∏ j : Fin r, g (p.2 j) := fun p => by
      rw [Fin.prod_univ_succ]; rfl
    rcases summable_prod_mul_nonneg hg_sum hsum_r hg_nn
      (fun w => Finset.prod_nonneg fun j _ => hg_nn (w j)) with ⟨hsum_prod, hval_prod⟩
    have hsum_eq : Summable (fun w : Fin (r + 1) → ℕ => ∏ j : Fin (r + 1), g (w j)) := by
      rw [← e.symm.summable_iff]
      exact hsum_prod.congr fun p => (hprod_eq p).symm
    refine ⟨hsum_eq, ?_⟩
    rw [← e.symm.tsum_eq]
    simp_rw [hprod_eq]
    rw [hval_prod, hval_r, pow_succ']

/-- Injectivity of the permutation action `(v, σ) ↦ (fun j => v (σ j) - (n + 1))`
    from `OrderedAbove r n × Equiv.Perm (Fin r)` into `Fin r → ℕ`. -/
def orderedPermEmbed (r n : ℕ) : OrderedAbove r n × Equiv.Perm (Fin r) → (Fin r → ℕ) :=
  fun p j => p.1.1 (p.2 j) - (n + 1)

lemma orderedPermEmbed_injective (r n : ℕ) : Function.Injective (orderedPermEmbed r n) := by
  intro ⟨v₁, σ₁⟩ ⟨v₂, σ₂⟩ h
  have hval : ∀ j : Fin r, v₁.1 (σ₁ j) = v₂.1 (σ₂ j) := fun j => by
    have hj := congrFun h j
    dsimp only [orderedPermEmbed] at hj
    have h1 : n + 1 ≤ v₁.1 (σ₁ j) := v₁.2.2 (σ₁ j)
    have h2 : n + 1 ≤ v₂.1 (σ₂ j) := v₂.2.2 (σ₂ j)
    omega
  -- Ranges of v₁ and v₂ coincide, and both are StrictAnti on Fin r, hence v₁ = v₂!
  have hrange : Finset.univ.image v₁.1 = Finset.univ.image v₂.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨σ₂ (σ₁.symm a), by simpa using (hval (σ₁.symm a)).symm⟩
    · rintro ⟨b, rfl⟩; exact ⟨σ₁ (σ₂.symm b), by simpa using hval (σ₂.symm b)⟩
  have hv_eq : v₁.1 = v₂.1 := by
    -- Order-preserving equivalence between `Fin r` and `Finset.image v` in OrderDual determines `v` uniquely
    have hmono1 : StrictMono (fun i : Fin r => OrderDual.toDual (v₁.1 i)) := v₁.2.1
    have hmono2 : StrictMono (fun i : Fin r => OrderDual.toDual (v₂.1 i)) := v₂.2.1
    have hcard : ∀ i : Fin r, (Finset.univ.filter (fun j : Fin r => v₁.1 i < v₁.1 j)).card = i.1 := fun i => by
      have hfilt : Finset.univ.filter (fun j : Fin r => v₁.1 i < v₁.1 j) =
          Finset.univ.filter (fun j : Fin r => j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact v₁.2.1.lt_iff_gt
      rw [hfilt]
      have hbij : (Finset.univ.filter (fun j : Fin r => j < i)).card = (Finset.range i.1).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro a ha; exact ⟨⟨a, lt_trans (Finset.mem_range.mp ha) i.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hcard2 : ∀ i : Fin r, (Finset.univ.filter (fun j : Fin r => v₂.1 i < v₂.1 j)).card = i.1 := fun i => by
      have hfilt : Finset.univ.filter (fun j : Fin r => v₂.1 i < v₂.1 j) =
          Finset.univ.filter (fun j : Fin r => j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact v₂.2.1.lt_iff_gt
      rw [hfilt]
      have hbij : (Finset.univ.filter (fun j : Fin r => j < i)).card = (Finset.range i.1).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro a ha; exact ⟨⟨a, lt_trans (Finset.mem_range.mp ha) i.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
      rw [hbij, Finset.card_range]
    ext i
    have hmem : v₁.1 i ∈ Finset.univ.image v₂.1 := by
      rw [← hrange]; exact Finset.mem_image_of_mem v₁.1 (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    have hgt_eq : (Finset.univ.filter (fun j : Fin r => v₁.1 i < v₁.1 j)).card =
        (Finset.univ.filter (fun j : Fin r => v₂.1 k < v₂.1 j)).card := by
      have h1 : (Finset.univ.filter (fun j : Fin r => v₁.1 i < v₁.1 j)).image v₁.1 =
          (Finset.univ.image v₁.1).filter (fun x => v₁.1 i < x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hj⟩, by rintro ⟨⟨j, rfl⟩, hx⟩; exact ⟨j, hx, rfl⟩⟩
      have h2 : (Finset.univ.filter (fun j : Fin r => v₂.1 k < v₂.1 j)).image v₂.1 =
          (Finset.univ.image v₂.1).filter (fun x => v₂.1 k < x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hj⟩, by rintro ⟨⟨j, rfl⟩, hx⟩; exact ⟨j, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ v₁.2.1.injective, h1, hrange, ← hk,
        ← h2, Finset.card_image_of_injective _ v₂.2.1.injective]
    rw [hcard i, hcard2 k] at hgt_eq
    have hik : i = k := Fin.ext hgt_eq
    rw [← hik] at hk; exact hk.symm
  have hv_sub : v₁ = v₂ := Subtype.ext hv_eq
  subst hv_sub
  have hσ_eq : σ₁ = σ₂ := by
    ext j; exact congrArg Fin.val (v₁.2.1.injective (hval j))
  subst hσ_eq; rfl

lemma range_orderedPermEmbed (r n : ℕ) :
    Set.range (orderedPermEmbed r n) = {w : Fin r → ℕ | Function.Injective w} := by
  ext w
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨v, σ⟩, rfl⟩ j₁ j₂ h
    dsimp only [orderedPermEmbed] at h
    have h1 : n + 1 ≤ v.1 (σ j₁) := v.2.2 (σ j₁)
    have h2 : n + 1 ≤ v.1 (σ j₂) := v.2.2 (σ j₂)
    exact σ.injective (v.2.1.injective (by omega))
  · intro hw_inj
    -- Sort the `r` distinct values `n + 1 + w j` in strictly decreasing order!
    let S : Finset ℕ := Finset.univ.image (fun j : Fin r => n + 1 + w j)
    have hS_card : S.card = r := by
      rw [Finset.card_image_of_injective _ (fun a b h => hw_inj (by omega)), Finset.card_fin]
    let e_asc : Fin r ≃o S := S.orderIsoOfFin hS_card
    let v_fn : Fin r → ℕ := fun i => (e_asc i.rev).1
    have hv_anti : StrictAnti v_fn := fun a b hab => by
      dsimp only [v_fn]
      exact e_asc.strictMono (Fin.rev_lt_rev.mpr hab)
    have hv_gt : ∀ i : Fin r, n < v_fn i := fun i => by
      have hmem : v_fn i ∈ S := (e_asc i.rev).2
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      omega
    let v : OrderedAbove r n := ⟨v_fn, hv_anti, hv_gt⟩
    let σ_fun : Fin r → Fin r := fun j =>
      (e_asc.symm ⟨n + 1 + w j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩).rev
    have hσ_inj : Function.Injective σ_fun := fun a b h => by
      dsimp only [σ_fun] at h
      have h1 := Fin.rev_injective h
      have h2 := e_asc.symm.injective h1
      have h3 : n + 1 + w a = n + 1 + w b := congrArg Subtype.val h2
      exact hw_inj (by omega)
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
    refine ⟨⟨v, σ⟩, ?_⟩
    ext j
    dsimp only [orderedPermEmbed, v, v_fn, σ, σ_fun]
    rw [Equiv.ofBijective_apply, Fin.rev_rev, OrderIso.apply_symm_apply]
    dsimp only
    omega

private lemma tsum_perm_const (r : ℕ) (c : ℝ) :
    (∑' _σ : Equiv.Perm (Fin r), c) = (r.factorial : ℝ) * c := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma orderedAbove_fact_tsum {r n : ℕ} {f : ℕ → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : Summable f) :
    Summable (fun v : OrderedAbove r n => ∏ j : Fin r, f (v.1 j)) ∧
    ((r.factorial : ℝ) * ∑' v : OrderedAbove r n, ∏ j : Fin r, f (v.1 j) =
      ∑' w : Fin r → ℕ, Set.indicator {w : Fin r → ℕ | Function.Injective w}
        (fun w => ∏ j : Fin r, f (n + 1 + w j)) w) := by
  let g : ℕ → ℝ := fun d => f (n + 1 + d)
  have hg_nn : ∀ d, 0 ≤ g d := fun d => hf_nn _
  have hg_sum : Summable g := hf_sum.comp_injective fun a b h => by omega
  rcases summable_fin_pi_prod (r := r) hg_nn hg_sum with ⟨hpi_sum, _⟩
  let emb := orderedPermEmbed r n
  have hemb_inj := orderedPermEmbed_injective r n
  have hemb_prod : ∀ p : OrderedAbove r n × Equiv.Perm (Fin r),
      (∏ j : Fin r, g (emb p j)) = ∏ j : Fin r, f (p.1.1 j) := fun ⟨v, σ⟩ => by
    dsimp only [g, emb, orderedPermEmbed]
    have h1 : ∀ j : Fin r, n + 1 + (v.1 (σ j) - (n + 1)) = v.1 (σ j) := fun j => by
      have := v.2.2 (σ j); omega
    simp_rw [h1]
    exact Fintype.prod_equiv σ (fun j => f (v.1 (σ j))) (fun j => f (v.1 j)) (fun _ => rfl)
  have hsum_pair : Summable (fun p : OrderedAbove r n × Equiv.Perm (Fin r) => ∏ j : Fin r, f (p.1.1 j)) := by
    refine (hpi_sum.comp_injective hemb_inj).congr fun p => ?_
    exact hemb_prod p
  have hsum_ord : Summable (fun v : OrderedAbove r n => ∏ j : Fin r, f (v.1 j)) := by
    let φ : OrderedAbove r n → (Fin r → ℕ) := fun v j => v.1 j - (n + 1)
    have hφ_inj : Function.Injective φ := by
      intro v₁ v₂ h
      apply Subtype.ext; ext j
      have hj := congrFun h j
      dsimp only [φ] at hj
      have h1 := v₁.2.2 j; have h2 := v₂.2.2 j; omega
    refine (hpi_sum.comp_injective hφ_inj).congr fun v => ?_
    dsimp only [Function.comp_def, g, φ]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := v.2.2 j; congr 1; omega
  refine ⟨hsum_ord, ?_⟩
  have h1 : (∑' w : Fin r → ℕ, Set.indicator {w : Fin r → ℕ | Function.Injective w}
      (fun w => ∏ j : Fin r, f (n + 1 + w j)) w) =
      ∑' p : OrderedAbove r n × Equiv.Perm (Fin r), ∏ j : Fin r, f (n + 1 + emb p j) := by
    rw [← range_orderedPermEmbed r n, tsum_indicator_range_eq' hemb_inj]
  have h2 : (∑' p : OrderedAbove r n × Equiv.Perm (Fin r), ∏ j : Fin r, f (n + 1 + emb p j)) =
      ∑' p : OrderedAbove r n × Equiv.Perm (Fin r), ∏ j : Fin r, f (p.1.1 j) :=
    tsum_congr hemb_prod
  have h3 : (∑' p : OrderedAbove r n × Equiv.Perm (Fin r), ∏ j : Fin r, f (p.1.1 j)) =
      (r.factorial : ℝ) * ∑' v : OrderedAbove r n, ∏ j : Fin r, f (v.1 j) := by
    rw [hsum_pair.tsum_prod' (fun _ => summable_of_hasFiniteSupport (Set.toFinite _))]
    simp_rw [tsum_perm_const, tsum_mul_left]
  exact (h1.trans (h2.trans h3)).symm

/-- Combinatorial sandwich for ordered-age sums over `OrderedAbove r n`:
    `S^r - r^2 f(n+1) S^{r-1} ≤ r! * ∑_{v ∈ OrderedAbove r n} ∏ f(v j) ≤ S^r`,
    and the tail-slice bound for `v 0 > K * n`. -/
theorem orderedAbove_prod_bounds {r n : ℕ} {f : ℕ → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) (hf_sum : Summable f) :
    let S := ∑' d : ℕ, f (n + 1 + d)
    Summable (fun v : OrderedAbove r n => ∏ j : Fin r, f (v.1 j)) ∧
    ((r.factorial : ℝ) * ∑' v : OrderedAbove r n, ∏ j : Fin r, f (v.1 j) ≤ S ^ r) ∧
    (1 ≤ r → S ^ r - ((r * r : ℕ) : ℝ) * f (n + 1) * S ^ (r - 1) ≤
      (r.factorial : ℝ) * ∑' v : OrderedAbove r n, ∏ j : Fin r, f (v.1 j)) := by
  intro S
  let g : ℕ → ℝ := fun d => f (n + 1 + d)
  have hg_nn : ∀ d, 0 ≤ g d := fun d => hf_nn _
  have hg_sum : Summable g := hf_sum.comp_injective fun a b h => by omega
  rcases summable_fin_pi_prod (r := r) hg_nn hg_sum with ⟨hpi_sum, hpi_val⟩
  have hS_eq : S = ∑' d : ℕ, g d := rfl
  rcases orderedAbove_fact_tsum (r := r) (n := n) hf_nn hf_sum with ⟨hsum_ord, hfact_tsum⟩
  refine ⟨hsum_ord, ?_, ?_⟩
  · rw [hfact_tsum, ← hpi_val]
    refine Summable.tsum_le_tsum (fun w => ?_) (hpi_sum.indicator _) hpi_sum
    by_cases hw : Function.Injective w
    · rw [Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw]; exact Finset.prod_nonneg fun j _ => hg_nn _
  · intro hr
    rw [hfact_tsum, ← hpi_val]
    have hsplit : (∑' w : Fin r → ℕ, ∏ j : Fin r, g (w j)) =
        (∑' w : Fin r → ℕ, Set.indicator {w : Fin r → ℕ | Function.Injective w}
          (fun w => ∏ j : Fin r, g (w j)) w) +
        (∑' w : Fin r → ℕ, Set.indicator {w : Fin r → ℕ | ¬ Function.Injective w}
          (fun w => ∏ j : Fin r, g (w j)) w) := by
      rw [← Summable.tsum_add (hpi_sum.indicator _) (hpi_sum.indicator _)]
      congr 1; ext w
      by_cases hw : Function.Injective w
      · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem (by simp [hw]), add_zero]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_mem hw, zero_add]
    suffices hdiag : (∑' w : Fin r → ℕ, Set.indicator {w : Fin r → ℕ | ¬ Function.Injective w}
          (fun w => ∏ j : Fin r, g (w j)) w) ≤ ((r * r : ℕ) : ℝ) * f (n + 1) * S ^ (r - 1) by
      linarith
    -- Pointwise bound: indicator {¬ Injective w} ≤ ∑_{a : Fin r} ∑_{b : Fin r} indicator {a ≠ b ∧ w a = w b}
    have hpt_le : ∀ w : Fin r → ℕ,
        Set.indicator {w : Fin r → ℕ | ¬ Function.Injective w} (fun w => ∏ j : Fin r, g (w j)) w ≤
        ∑ p : Fin r × Fin r, Set.indicator {w : Fin r → ℕ | p.1 ≠ p.2 ∧ w p.1 = w p.2}
          (fun w => ∏ j : Fin r, g (w j)) w := fun w => by
      by_cases hw : Function.Injective w
      · rw [Set.indicator_of_notMem (by simp [hw])]
        exact Finset.sum_nonneg fun p _ => Set.indicator_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => hg_nn _) _
      · rw [Set.indicator_of_mem hw]
        have hex : ∃ a b : Fin r, a ≠ b ∧ w a = w b := by
          unfold Function.Injective at hw; push Not at hw
          rcases hw with ⟨a, b, hab, hne⟩; exact ⟨a, b, hne, hab⟩
        rcases hex with ⟨a, b, hne, hab⟩
        have hle := Finset.single_le_sum (s := Finset.univ)
          (f := fun p : Fin r × Fin r => Set.indicator {w : Fin r → ℕ | p.1 ≠ p.2 ∧ w p.1 = w p.2}
            (fun w => ∏ j : Fin r, g (w j)) w)
          (fun p _ => Set.indicator_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => hg_nn _) _)
          (Finset.mem_univ (a, b))
        rwa [Set.indicator_of_mem (show w ∈ {w : Fin r → ℕ | a ≠ b ∧ w a = w b} from ⟨hne, hab⟩)] at hle
    have hsum_rhs : Summable (fun w : Fin r → ℕ =>
        ∑ p : Fin r × Fin r, Set.indicator {w : Fin r → ℕ | p.1 ≠ p.2 ∧ w p.1 = w p.2}
          (fun w => ∏ j : Fin r, g (w j)) w) :=
      summable_sum fun p _ => hpi_sum.indicator _
    have hstep1 := Summable.tsum_le_tsum hpt_le (hpi_sum.indicator _) hsum_rhs
    rw [Summable.tsum_finsetSum fun p _ => hpi_sum.indicator _] at hstep1
    -- For each pair p = (a, b), bound its tsum by f (n + 1) * S ^ (r - 1)
    have hpair_bd : ∀ p : Fin r × Fin r,
        (∑' w : Fin r → ℕ, Set.indicator {w : Fin r → ℕ | p.1 ≠ p.2 ∧ w p.1 = w p.2}
          (fun w => ∏ j : Fin r, g (w j)) w) ≤ f (n + 1) * S ^ (r - 1) := fun ⟨a, b⟩ => by
      by_cases hab : a = b
      · have hemp : {w : Fin r → ℕ | a ≠ b ∧ w a = w b} = ∅ := by ext w; simp [hab]
        rw [hemp, Set.indicator_empty, tsum_zero]
        exact mul_nonneg (hf_nn _) (pow_nonneg (tsum_nonneg hg_nn) _)
      · -- Drop coordinate b: injection {w // w a = w b} → (Fin (r - 1) → ℕ)
        have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
        let eq_r : Fin r ≃ Fin (r - 1 + 1) := finCongr hr1.symm
        let b' : Fin (r - 1 + 1) := eq_r b
        let drop_b : {w : Fin r → ℕ // w a = w b} → (Fin (r - 1) → ℕ) :=
          fun w j => w.1 (eq_r.symm (b'.succAbove j))
        have hdrop_inj : Function.Injective drop_b := by
          intro w₁ w₂ h
          apply Subtype.ext; ext i
          have hne_eq : ∀ i' : Fin r, i' ≠ b → w₁.1 i' = w₂.1 i' := fun i' hi' => by
            have hne' : eq_r i' ≠ b' := fun h0 => hi' (eq_r.injective h0)
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne'
            have hjj := congrFun h j
            dsimp only [drop_b] at hjj
            rwa [hj, eq_r.symm_apply_apply] at hjj
          by_cases hib : i = b
          · subst hib; rw [← w₁.2, ← w₂.2]; exact hne_eq a hab
          · exact hne_eq i hib
        have hprod_le : ∀ w : {w : Fin r → ℕ // w a = w b},
            (∏ j : Fin r, g (w.1 j)) ≤ f (n + 1) * ∏ j : Fin (r - 1), g (drop_b w j) := fun w => by
          have h1 : (∏ j : Fin r, g (w.1 j)) = ∏ j : Fin (r - 1 + 1), g (w.1 (eq_r.symm j)) :=
            Fintype.prod_equiv eq_r (fun j => g (w.1 j)) (fun j => g (w.1 (eq_r.symm j)))
              (fun j => by simp)
          rw [h1, Fin.prod_univ_succAbove (fun j => g (w.1 (eq_r.symm j))) b', eq_r.symm_apply_apply]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => hg_nn _)
          exact hf_anti (by omega : n + 1 ≤ n + 1 + w.1 b)
        rcases summable_fin_pi_prod (r := r - 1) hg_nn hg_sum with ⟨hpi_sum', hpi_val'⟩
        have hset_eq : {w : Fin r → ℕ | a ≠ b ∧ w a = w b} = {w : Fin r → ℕ | w a = w b} := by
          ext w; simp [hab]
        rw [hset_eq, ← tsum_subtype]
        have hsub_sum : Summable (fun w : {w : Fin r → ℕ // w a = w b} => ∏ j : Fin r, g (w.1 j)) :=
          hpi_sum.subtype _
        have hrhs_sum : Summable (fun w : {w : Fin r → ℕ // w a = w b} =>
            f (n + 1) * ∏ j : Fin (r - 1), g (drop_b w j)) :=
          (hpi_sum'.comp_injective hdrop_inj).mul_left (f (n + 1))
        calc (∑' w : {w : Fin r → ℕ // w a = w b}, ∏ j : Fin r, g (w.1 j))
            ≤ ∑' w : {w : Fin r → ℕ // w a = w b}, f (n + 1) * ∏ j : Fin (r - 1), g (drop_b w j) :=
              Summable.tsum_le_tsum hprod_le hsub_sum hrhs_sum
          _ = f (n + 1) * ∑' w : {w : Fin r → ℕ // w a = w b}, ∏ j : Fin (r - 1), g (drop_b w j) :=
              tsum_mul_left
          _ ≤ f (n + 1) * ∑' u : Fin (r - 1) → ℕ, ∏ j : Fin (r - 1), g (u j) := by
              refine mul_le_mul_of_nonneg_left ?_ (hf_nn _)
              exact tsum_comp_le_tsum_of_inj hpi_sum' (fun u => Finset.prod_nonneg fun _ _ => hg_nn _) hdrop_inj
          _ = f (n + 1) * S ^ (r - 1) := by rw [hpi_val', hS_eq]
    calc _ ≤ ∑ p : Fin r × Fin r, (∑' w : Fin r → ℕ,
            Set.indicator {w : Fin r → ℕ | p.1 ≠ p.2 ∧ w p.1 = w p.2}
              (fun w => ∏ j : Fin r, g (w j)) w) := hstep1
      _ ≤ ∑ _p : Fin r × Fin r, f (n + 1) * S ^ (r - 1) := Finset.sum_le_sum fun p _ => hpair_bd p
      _ = ((r * r : ℕ) : ℝ) * f (n + 1) * S ^ (r - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- Combinatorial tail-slice bound for `v 0 > K * n`:
    `∑'_{v : OrderedAbove r n, v 0 > K * n} ∏ f(v j) ≤ (∑'_{d, n+1+d > K n} f(n+1+d)) * S^{r-1} / (r-1)!`. -/
theorem orderedAbove_gt_K_bound {r n : ℕ} (hr : 0 < r) {K : ℝ} {f : ℕ → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) (hf_sum : Summable f) :
    let S := ∑' d : ℕ, f (n + 1 + d)
    let S_K := ∑' d : ℕ, if K * (n : ℝ) < ((n + 1 + d : ℕ) : ℝ) then f (n + 1 + d) else 0
    (∑' v : OrderedAbove r n,
      if K * (n : ℝ) < (v.1 ⟨0, hr⟩ : ℝ) then ∏ j : Fin r, f (v.1 j) else 0) ≤
      S_K * S ^ (r - 1) / ((r - 1).factorial : ℝ) := by
  intro S S_K
  let g : ℕ → ℝ := fun d => f (n + 1 + d)
  have hg_nn : ∀ d, 0 ≤ g d := fun d => hf_nn _
  have hg_sum : Summable g := hf_sum.comp_injective fun a b h => by omega
  rcases summable_fin_pi_prod (r := r) hg_nn hg_sum with ⟨hpi_sum, _⟩
  rcases summable_fin_pi_prod (r := r - 1) hg_nn hg_sum with ⟨hpi_sum', hpi_val'⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hfact_eq : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    have h1 : r.factorial = r * (r - 1).factorial := (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
    exact_mod_cast h1
  have hfact_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r - 1)
  rw [le_div_iff₀ hfact_pos]
  -- Multiply both sides by r > 0 and bound via orderedPermEmbed into {w : Fin r → ℕ | ∃ j, n+1+w j > K*n}
  suffices hmul_r : (r.factorial : ℝ) * (∑' v : OrderedAbove r n,
      if K * (n : ℝ) < (v.1 ⟨0, hr⟩ : ℝ) then ∏ j : Fin r, f (v.1 j) else 0) ≤
      (r : ℝ) * (S_K * S ^ (r - 1)) by
    rw [hfact_eq, mul_assoc] at hmul_r
    have hle := le_of_mul_le_mul_left hmul_r hr_pos
    linarith
  let emb := orderedPermEmbed r n
  have hemb_inj := orderedPermEmbed_injective r n
  have hord_sum := (orderedAbove_prod_bounds (r := r) (n := n) hf_nn hf_anti hf_sum).1
  let P_v : OrderedAbove r n → Prop := fun v => K * (n : ℝ) < (v.1 ⟨0, hr⟩ : ℝ)
  let h_pair : OrderedAbove r n × Equiv.Perm (Fin r) → ℝ := fun p =>
    if P_v p.1 then ∏ j : Fin r, f (p.1.1 j) else 0
  have hh_sum : Summable h_pair := by
    have h1 : Summable (fun p : OrderedAbove r n × Equiv.Perm (Fin r) => ∏ j : Fin r, f (p.1.1 j)) := by
      refine (hpi_sum.comp_injective hemb_inj).congr fun ⟨v, σ⟩ => ?_
      dsimp only [Function.comp_def, g, emb, orderedPermEmbed]
      have h2 : ∀ j : Fin r, n + 1 + (v.1 (σ j) - (n + 1)) = v.1 (σ j) := fun j => by
        have := v.2.2 (σ j); omega
      simp_rw [h2]
      exact Fintype.prod_equiv σ (fun j => f (v.1 (σ j))) (fun j => f (v.1 j)) (fun _ => rfl)
    exact Summable.of_nonneg_of_le (fun p => by dsimp only [h_pair]; split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hf_nn _; exact le_rfl])
      (fun p => by dsimp only [h_pair]; split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => hf_nn _]) h1
  have hlhs_eq : (r.factorial : ℝ) * (∑' v : OrderedAbove r n,
      if K * (n : ℝ) < (v.1 ⟨0, hr⟩ : ℝ) then ∏ j : Fin r, f (v.1 j) else 0) =
      ∑' p : OrderedAbove r n × Equiv.Perm (Fin r), h_pair p := by
    rw [hh_sum.tsum_prod' (fun _ => summable_of_hasFiniteSupport (Set.toFinite _))]
    simp only [h_pair, P_v, tsum_perm_const, tsum_mul_left]
  rw [hlhs_eq]
  -- Bound each h_pair p ≤ ∑ j : Fin r, indicator {n+1+emb p j > K*n} (∏ g (emb p ·))
  let F_w : (Fin r → ℕ) → ℝ := fun w =>
    ∑ j : Fin r, if K * (n : ℝ) < ((n + 1 + w j : ℕ) : ℝ) then ∏ l : Fin r, g (w l) else 0
  have hF_sum : Summable F_w := summable_sum fun j _ =>
    Summable.of_nonneg_of_le
      (fun w => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hg_nn _; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => hg_nn _]) hpi_sum
  have hpt_le : ∀ p : OrderedAbove r n × Equiv.Perm (Fin r), h_pair p ≤ F_w (emb p) := fun ⟨v, σ⟩ => by
    dsimp only [h_pair, P_v, F_w]
    by_cases hgt : K * (n : ℝ) < (v.1 ⟨0, hr⟩ : ℝ)
    · rw [if_pos hgt]
      set j₀ : Fin r := σ.symm ⟨0, hr⟩
      have hj₀_val : n + 1 + emb (v, σ) j₀ = v.1 ⟨0, hr⟩ := by
        dsimp only [emb, orderedPermEmbed, j₀]; simp only [Equiv.apply_symm_apply]
        have := v.2.2 ⟨0, hr⟩; omega
      have hprod_eq : (∏ l : Fin r, g (emb (v, σ) l)) = ∏ l : Fin r, f (v.1 l) := by
        dsimp only [g, emb, orderedPermEmbed]
        have h2 : ∀ l : Fin r, n + 1 + (v.1 (σ l) - (n + 1)) = v.1 (σ l) := fun l => by
          have := v.2.2 (σ l); omega
        simp_rw [h2]
        exact Fintype.prod_equiv σ (fun l => f (v.1 (σ l))) (fun l => f (v.1 l)) (fun _ => rfl)
      have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin r => if K * (n : ℝ) < ((n + 1 + emb (v, σ) j : ℕ) : ℝ) then ∏ l : Fin r, g (emb (v, σ) l) else 0)
        (fun j _ => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hg_nn _; exact le_rfl])
        (Finset.mem_univ j₀)
      calc (∏ l : Fin r, f (v.1 l))
          = (if K * (n : ℝ) < ((n + 1 + emb (v, σ) j₀ : ℕ) : ℝ) then ∏ l : Fin r, g (emb (v, σ) l) else 0) := by
            rw [hj₀_val, if_pos hgt, hprod_eq]
        _ ≤ _ := hsingle
    · rw [if_neg hgt]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hg_nn _; exact le_rfl]
  have htsum_le : (∑' p : OrderedAbove r n × Equiv.Perm (Fin r), h_pair p) ≤ ∑' w : Fin r → ℕ, F_w w :=
    (Summable.tsum_le_tsum hpt_le hh_sum (hF_sum.comp_injective hemb_inj)).trans
      (tsum_comp_le_tsum_of_inj hF_sum
        (fun w => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hg_nn _; exact le_rfl])
        hemb_inj)
  refine htsum_le.trans ?_
  rw [Summable.tsum_finsetSum fun j _ => Summable.of_nonneg_of_le
    (fun w => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hg_nn _; exact le_rfl])
    (fun w => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => hg_nn _]) hpi_sum]
  -- Each coordinate j gives exactly S_K * S ^ (r - 1)
  have hj_eq : ∀ j : Fin r,
      (∑' w : Fin r → ℕ, if K * (n : ℝ) < ((n + 1 + w j : ℕ) : ℝ) then ∏ l : Fin r, g (w l) else 0) =
      S_K * S ^ (r - 1) := fun j => by
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    let eq_r : Fin r ≃ Fin (r - 1 + 1) := finCongr hr1.symm
    let j' : Fin (r - 1 + 1) := eq_r j
    let e : (Fin r → ℕ) ≃ ℕ × (Fin (r - 1) → ℕ) :=
      { toFun := fun w => (w j, fun l => w (eq_r.symm (j'.succAbove l)))
        invFun := fun p i => Fin.insertNth (α := fun _ => ℕ) j' p.1 p.2 (eq_r i)
        left_inv := fun w => by
          ext i
          dsimp only
          by_cases hi : eq_r i = j'
          · rw [hi, Fin.insertNth_apply_same]; congr 1; exact (eq_r.injective hi).symm
          · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hi
            rw [← hl, Fin.insertNth_apply_succAbove, hl, eq_r.symm_apply_apply]
        right_inv := fun p => by
          ext
          · dsimp only; exact Fin.insertNth_apply_same (α := fun _ => ℕ) j' p.1 p.2
          · dsimp only; rw [eq_r.apply_symm_apply]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℕ) j' p.1 p.2 _ }
    have hgK_sum : Summable (fun d : ℕ => if K * (n : ℝ) < ((n + 1 + d : ℕ) : ℝ) then g d else 0) :=
      Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact hg_nn d; exact le_rfl])
        (fun d => by split_ifs <;> [exact le_rfl; exact hg_nn d]) hg_sum
    rw [← e.symm.tsum_eq]
    have hpt : ∀ p : ℕ × (Fin (r - 1) → ℕ),
        (if K * (n : ℝ) < ((n + 1 + e.symm p j : ℕ) : ℝ) then ∏ l : Fin r, g (e.symm p l) else 0) =
        (if K * (n : ℝ) < ((n + 1 + p.1 : ℕ) : ℝ) then g p.1 else 0) * ∏ l : Fin (r - 1), g (p.2 l) := fun p => by
      have hej : e.symm p j = p.1 := by
        change Fin.insertNth (α := fun _ => ℕ) j' p.1 p.2 j' = p.1
        exact Fin.insertNth_apply_same (α := fun _ => ℕ) j' p.1 p.2
      have hprod : (∏ l : Fin r, g (e.symm p l)) = g p.1 * ∏ l : Fin (r - 1), g (p.2 l) := by
        have h1 : (∏ l : Fin r, g (e.symm p l)) = ∏ l : Fin (r - 1 + 1), g (e.symm p (eq_r.symm l)) :=
          Fintype.prod_equiv eq_r (fun l => g (e.symm p l)) (fun l => g (e.symm p (eq_r.symm l))) (fun _ => by simp)
        rw [h1, Fin.prod_univ_succAbove (fun l => g (e.symm p (eq_r.symm l))) j']
        congr 1
        · change g (Fin.insertNth (α := fun _ => ℕ) j' p.1 p.2 (eq_r (eq_r.symm j'))) = g p.1
          rw [eq_r.apply_symm_apply, Fin.insertNth_apply_same]
        · refine Finset.prod_congr rfl fun l _ => ?_
          change g (Fin.insertNth (α := fun _ => ℕ) j' p.1 p.2 (eq_r (eq_r.symm (j'.succAbove l)))) = g (p.2 l)
          rw [eq_r.apply_symm_apply, Fin.insertNth_apply_succAbove]
      rw [hej, hprod]; split_ifs <;> simp
    simp_rw [hpt]
    rw [(summable_prod_mul_nonneg hgK_sum hpi_sum'
      (fun d => by split_ifs <;> [exact hg_nn d; exact le_rfl])
      (fun u => Finset.prod_nonneg fun _ _ => hg_nn _)).2, hpi_val']
  simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

/-- Asymptotic tail sum: `∑_{d ≥ 0} F(a * (n + 1 + d)) / H(n) → a^(-α) / (α - 1)`. -/
theorem tail_sum_asymp {F : ℝ → ℝ} {α a : ℝ}
    (hα : 1 < α) (ha : 0 < a)
    (hanti : Antitone F) (hF_nn : ∀ t, 0 ≤ F t) (hF : RegularServiceTail α F) :
    Tendsto (fun n : ℕ => (∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) / H F (n : ℝ))
      atTop (𝓝 (a ^ (-α) / (α - 1))) := by
  have hβ : 0 < α - 1 := by linarith
  -- Integral asymptotic: (∫ z in Ioi 1, F (a * y * z) / F y) → a^(-α) / (α - 1) as y → ∞
  have hint_lim : Tendsto (fun y : ℝ => (∫ u in Set.Ioi y, F (a * u)) / H F y)
      atTop (𝓝 (a ^ (-α) / (α - 1))) := by
    set ζ : ℝ := (α - 1) / 2
    have hζ : 0 < ζ := by dsimp only [ζ]; linarith
    obtain ⟨y₀, hy₀_pos, _, _, C₂, hC₂_pos, hpot⟩ := regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
    have hFa_le : ∀ᶠ y in atTop, F (a * y) ≤ (2 * a ^ (-α)) * F y := by
      have hrat := (regularServiceTail_ratio hF ha).eventually
        (gt_mem_nhds (by linarith [Real.rpow_pos_of_pos ha (-α)] : a ^ (-α) < 2 * a ^ (-α)))
      filter_upwards [hrat, regularServiceTail_pos hF] with y hy hFy
      exact ((div_lt_iff₀ hFy).mp hy).le
    let G : ℝ → ℝ → ℝ := fun y z => F (a * y * z) / F y
    let bound : ℝ → ℝ := fun z => (2 * a ^ (-α) * C₂) * z ^ (-α + ζ)
    have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by dsimp only [ζ]; linarith : -α + ζ < -1) one_pos).const_mul _
    have hG_meas : ∀ᶠ y in atTop, AEStronglyMeasurable (G y) (volume.restrict (Set.Ioi (1 : ℝ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hm : Antitone (fun z : ℝ => F (a * y * z)) := fun z₁ z₂ hle =>
        hanti (mul_le_mul_of_nonneg_left hle (mul_pos ha hy).le)
      exact (hm.measurable.div_const (F y)).aestronglyMeasurable
    have hG_bd : ∀ᶠ y in atTop, ∀ᵐ z ∂(volume.restrict (Set.Ioi (1 : ℝ))), ‖G y z‖ ≤ bound z := by
      filter_upwards [eventually_ge_atTop (max (y₀ / a) 1), hFa_le, regularServiceTail_pos hF,
        (tendsto_id.const_mul_atTop ha).eventually (regularServiceTail_pos hF)] with y hy hFa hFy hFay
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hy)
      have hay_ge : y₀ ≤ a * y := (div_le_iff₀' ha).mp (le_trans (le_max_left _ _) hy)
      have hpot_z := (hpot (a * y) hay_ge z (le_of_lt hz)).2
      rw [mul_comm z (a * y)] at hpot_z
      have hFay_pos : 0 < F (a * y) := hFay
      have hle1 : F (a * y * z) ≤ C₂ * z ^ (-α + ζ) * F (a * y) := (div_le_iff₀ hFay_pos).mp hpot_z
      dsimp only [G, bound]
      rw [Real.norm_of_nonneg (div_nonneg (hF_nn _) hFy.le), div_le_iff₀ hFy]
      calc F (a * y * z) ≤ C₂ * z ^ (-α + ζ) * F (a * y) := hle1
        _ ≤ C₂ * z ^ (-α + ζ) * ((2 * a ^ (-α)) * F y) :=
            mul_le_mul_of_nonneg_left hFa (mul_nonneg hC₂_pos.le (Real.rpow_nonneg (lt_trans one_pos hz).le _))
        _ = 2 * a ^ (-α) * C₂ * z ^ (-α + ζ) * F y := by ring
    have hG_lim : ∀ᵐ z ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        Tendsto (fun y => G y z) atTop (𝓝 (a ^ (-α) * z ^ (-α))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz_pos : 0 < z := lt_trans one_pos hz
      have h1 := regularServiceTail_ratio hF (mul_pos ha hz_pos)
      rw [Real.mul_rpow ha.le hz_pos.le] at h1
      refine h1.congr fun y => by dsimp only [G]; congr 2; ring
    have hdct := tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bd hbound_int hG_lim
    have hval : ∫ z in Set.Ioi (1 : ℝ), a ^ (-α) * z ^ (-α) = a ^ (-α) / (α - 1) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α < -1) one_pos,
        Real.one_rpow]
      have hsub : (-1 : ℝ) / (-α + 1) = 1 / (α - 1) := by
        rw [show (-α + 1 : ℝ) = -(α - 1) by ring, div_neg, neg_div, neg_neg]
      rw [hsub]; ring
    rw [hval] at hdct
    refine hdct.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with y hy hFy
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => F (a * u)) (1 : ℝ) hy
    simp only [mul_one, smul_eq_mul] at hsub
    have h1 : (∫ u in Set.Ioi y, F (a * u)) = y * ∫ z in Set.Ioi (1 : ℝ), F (a * y * z) := by
      have h2 : (∫ z in Set.Ioi (1 : ℝ), F (a * y * z)) = y⁻¹ * ∫ u in Set.Ioi y, F (a * u) := by
        simpa only [mul_assoc] using hsub
      rw [h2, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
    unfold H
    rw [h1, mul_div_mul_left _ _ hy.ne', ← integral_div]
  -- Sandwich discrete sum by integral on Ioi (n + 1) and F(a*(n+1)) + integral on Ioi (n + 1)
  have hsum_int : ∀ n : ℕ, 0 < n →
      IntegrableOn (fun u : ℝ => F (a * u)) (Set.Ioi ((n + 1 : ℕ) : ℝ)) volume →
      (∫ u in Set.Ioi ((n + 1 : ℕ) : ℝ), F (a * u)) ≤ (∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) ∧
      (∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) ≤
        F (a * ((n + 1 : ℕ) : ℝ)) + ∫ u in Set.Ioi ((n + 1 : ℕ) : ℝ), F (a * u) := by
    intro n _ hint
    have hdecomp : Set.Ioi ((n + 1 : ℕ) : ℝ) = ⋃ d : ℕ, Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hu
        set d : ℕ := ⌈u - ((n + 1 : ℕ) : ℝ)⌉₊ - 1
        have hpos : 0 < u - ((n + 1 : ℕ) : ℝ) := by linarith
        have hceil_pos : 1 ≤ ⌈u - ((n + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr hpos
        refine ⟨d, ?_, ?_⟩
        · have hlt := Nat.lt_ceil.mp (show d < ⌈u - ((n + 1 : ℕ) : ℝ)⌉₊ by dsimp only [d]; omega)
          push_cast at hlt ⊢; linarith
        · have hle : u - ((n + 1 : ℕ) : ℝ) ≤ (⌈u - ((n + 1 : ℕ) : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          have hd1 : d + 1 = ⌈u - ((n + 1 : ℕ) : ℝ)⌉₊ := by dsimp only [d]; omega
          have hd1' : ((n + 1 + d + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + (⌈u - ((n + 1 : ℕ) : ℝ)⌉₊ : ℝ) := by
            rw [← hd1]; push_cast; ring
          linarith
      · rintro ⟨d, h1, _⟩; push_cast at h1 ⊢; linarith
    have hdisj : Pairwise (Function.onFun Disjoint fun d : ℕ => Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ)) := by
      intro d₁ d₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      simp only [Set.mem_Ioc] at hu₁ hu₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((n + 1 + d₁ + 1 : ℕ) : ℝ) ≤ ((n + 1 + d₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 + d₁ + 1 ≤ n + 1 + d₂)
        linarith
      · have hle : ((n + 1 + d₂ + 1 : ℕ) : ℝ) ≤ ((n + 1 + d₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 + d₂ + 1 ≤ n + 1 + d₁)
        linarith
    have hint_tsum : (∫ u in Set.Ioi ((n + 1 : ℕ) : ℝ), F (a * u)) =
        ∑' d : ℕ, ∫ u in Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ), F (a * u) := by
      rw [hdecomp, integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rwa [← hdecomp])]
    have hpiece_bounds : ∀ d : ℕ,
        F (a * ((n + 1 + d + 1 : ℕ) : ℝ)) ≤
          (∫ u in Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ), F (a * u)) ∧
        (∫ u in Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ), F (a * u)) ≤
          F (a * ((n + 1 + d : ℕ) : ℝ)) := fun d => by
      have hint_d : IntegrableOn (fun u : ℝ => F (a * u))
          (Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ)) volume :=
        hint.mono_set (by rw [hdecomp]; exact Set.subset_iUnion (fun d' : ℕ => Set.Ioc ((n + 1 + d' : ℕ) : ℝ) ((n + 1 + d' + 1 : ℕ) : ℝ)) d)
      have hvol : volume.real (Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ)) = 1 := by
        rw [Real.volume_real_Ioc_of_le (by push_cast; linarith)]; push_cast; ring
      constructor
      · have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_d measurableSet_Ioc
          fun u hu => hanti (mul_le_mul_of_nonneg_left hu.2 ha.le)
        rwa [setIntegral_const, smul_eq_mul, hvol, one_mul] at h1
      · have h1 := setIntegral_mono_on hint_d (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun u hu => hanti (mul_le_mul_of_nonneg_left hu.1.le ha.le)
        rwa [setIntegral_const, smul_eq_mul, hvol, one_mul] at h1
    have hsum_int_pieces : Summable (fun d : ℕ => ∫ u in Set.Ioc ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ), F (a * u)) := by
      have := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rwa [← hdecomp] : IntegrableOn _ _ _)
      exact this.summable
    have hsum_shift : Summable (fun d : ℕ => F (a * ((n + 1 + d + 1 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun d => hF_nn _) (fun d => (hpiece_bounds d).1) hsum_int_pieces
    have hsum_main : Summable (fun d : ℕ => F (a * ((n + 1 + d : ℕ) : ℝ))) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_shift.congr fun d => by rw [show n + 1 + d + 1 = n + 1 + (d + 1) by omega]
    constructor
    · rw [hint_tsum]
      exact Summable.tsum_le_tsum (fun d => (hpiece_bounds d).2) hsum_int_pieces hsum_main
    · rw [hsum_main.tsum_eq_zero_add, Nat.add_zero, hint_tsum]
      refine add_le_add le_rfl ?_
      exact Summable.tsum_le_tsum (fun d => (hpiece_bounds d).1) hsum_shift hsum_int_pieces
  -- Show integrability on Ioi (n+1) eventually, H(n+1)/H(n) → 1, F(a*(n+1))/H(n) → 0, and squeeze!
  have hF_shift : Tendsto (fun n : ℕ => F ((n + 1 : ℕ) : ℝ) / F (n : ℝ)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow1 : Tendsto (fun c : ℝ => c ^ (-α)) (𝓝 1) (𝓝 1) := by
      simpa using (Real.continuousAt_rpow_const (1 : ℝ) (-α) (Or.inl one_ne_zero)).tendsto
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hpow1 (ε / 2) (by positivity)
    set c : ℝ := 1 + δ / 2
    have hc_gt1 : 1 < c := by dsimp only [c]; linarith
    have hc_pos : 0 < c := by linarith
    have hc_close : 1 - ε / 2 < c ^ (-α) := by
      have hd : dist c 1 < δ := by
        rw [Real.dist_eq]; dsimp only [c]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
      have h1 := hδ hd
      rw [Real.dist_eq, abs_lt] at h1; linarith
    have hrat := (regularServiceTail_ratio hF hc_pos).comp tendsto_natCast_atTop_atTop
    have hev := (hrat.eventually (lt_mem_nhds hc_close)).and
      ((tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)).and
        (eventually_ge_atTop (⌈2 / δ⌉₊ + 1)))
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hFc, hFn, hn_ge⟩
    have hn_le_cn : ((n + 1 : ℕ) : ℝ) ≤ c * (n : ℝ) := by
      have h1 : 2 / δ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈2 / δ⌉₊ ≤ n))
      have h2 : (1 : ℝ) ≤ (δ / 2) * (n : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp h1; linarith
      dsimp only [c]; push_cast; linarith
    have hlo : F (c * (n : ℝ)) / F (n : ℝ) ≤ F ((n + 1 : ℕ) : ℝ) / F (n : ℝ) :=
      div_le_div_of_nonneg_right (hanti hn_le_cn) hFn.le
    have hhi : F ((n + 1 : ℕ) : ℝ) / F (n : ℝ) ≤ 1 :=
      (div_le_one hFn).mpr (hanti (by push_cast; linarith))
    rw [Real.dist_eq, abs_lt]
    dsimp only [Function.comp_def] at hFc
    constructor <;> linarith
  have hH_shift : Tendsto (fun n : ℕ => H F ((n + 1 : ℕ) : ℝ) / H F (n : ℝ)) atTop (𝓝 1) := by
    have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      push_cast; field_simp
    have hmul := hnat.mul hF_shift
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
      with n hn hFn
    unfold H; field_simp
  have hF_over_H : Tendsto (fun n : ℕ => F (a * ((n + 1 : ℕ) : ℝ)) / H F (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (F (a * ((n + 1 : ℕ) : ℝ)) / F ((n + 1 : ℕ) : ℝ)) *
        (F ((n + 1 : ℕ) : ℝ) / F (n : ℝ)) * (1 / (n : ℝ))) atTop (𝓝 (a ^ (-α) * 1 * 0)) :=
      (((regularServiceTail_ratio hF ha).comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun n => by simp only [Function.comp_def]; push_cast; rfl).mul hF_shift |>.mul
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF),
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually (regularServiceTail_pos hF)]
      with n hn hFn hFn1
    have hFn1' : 0 < F ((n + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hFn1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    unfold H; field_simp [hFn.ne', hFn1'.ne', hn_ne]
  -- Integrability on Ioi (n + 1) eventually via Potter
  have hint_ev : ∀ᶠ n : ℕ in atTop, IntegrableOn (fun u : ℝ => F (a * u)) (Set.Ioi ((n + 1 : ℕ) : ℝ)) volume := by
    set ζ : ℝ := (α - 1) / 2
    have hζ_pos : 0 < ζ := by dsimp only [ζ]; linarith
    obtain ⟨y₀, hy₀_pos, _, _, C₂, hC₂_pos, hpot⟩ := regularServiceTail_potter_ge_one (by linarith) hanti hF hζ_pos
    filter_upwards [eventually_ge_atTop (⌈max (y₀ / a) 1⌉₊ + 1),
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop ha).eventually
        (regularServiceTail_pos hF)] with n hn hFa
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hge : max (y₀ / a) 1 ≤ ((n + 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈max (y₀ / a) 1⌉₊ ≤ n + 1))
    have hay : y₀ ≤ a * ((n + 1 : ℕ) : ℝ) := (div_le_iff₀' ha).mp (le_trans (le_max_left _ _) hge)
    have hFa' : 0 < F (a * ((n + 1 : ℕ) : ℝ)) := by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hFa
    set y : ℝ := ((n + 1 : ℕ) : ℝ)
    have hdom : IntegrableOn (fun u : ℝ => (F (a * y) * C₂ * y ^ (α - ζ)) * u ^ (-α + ζ)) (Set.Ioi y) volume :=
      (integrableOn_Ioi_rpow_of_lt (by dsimp only [ζ]; linarith : -α + ζ < -1) hn1_pos).const_mul _
    refine hdom.mono' ((hanti.comp_monotone (fun u₁ u₂ h => mul_le_mul_of_nonneg_left h ha.le)).measurable.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans hn1_pos hu
    have hpot_u := (hpot (a * y) hay (u / y) ((one_le_div hn1_pos).mpr hu.le)).2
    have heq_au : u / y * (a * y) = a * u := by field_simp
    rw [heq_au] at hpot_u
    have hle1 : F (a * u) ≤ C₂ * (u / y) ^ (-α + ζ) * F (a * y) := (div_le_iff₀ hFa').mp hpot_u
    rw [Real.norm_of_nonneg (hF_nn _)]
    have hpow_split : (u / y) ^ (-α + ζ) = y ^ (α - ζ) * u ^ (-α + ζ) := by
      rw [Real.div_rpow hu_pos.le hn1_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le]
      rw [show -(-α + ζ) = α - ζ by ring, mul_comm]
    rw [hpow_split] at hle1; linarith
  have hlo_lim : Tendsto (fun n : ℕ =>
      ((∫ u in Set.Ioi ((n + 1 : ℕ) : ℝ), F (a * u)) / H F ((n + 1 : ℕ) : ℝ)) *
        (H F ((n + 1 : ℕ) : ℝ) / H F (n : ℝ))) atTop (𝓝 (a ^ (-α) / (α - 1))) := by
    have h1 : Tendsto (fun n : ℕ => (∫ u in Set.Ioi ((n + 1 : ℕ) : ℝ), F (a * u)) / H F ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (a ^ (-α) / (α - 1))) :=
      (hint_lim.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun n => by simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
    simpa using h1.mul hH_shift
  have hhi_lim : Tendsto (fun n : ℕ =>
      F (a * ((n + 1 : ℕ) : ℝ)) / H F (n : ℝ) +
      ((∫ u in Set.Ioi ((n + 1 : ℕ) : ℝ), F (a * u)) / H F ((n + 1 : ℕ) : ℝ)) *
        (H F ((n + 1 : ℕ) : ℝ) / H F (n : ℝ))) atTop (𝓝 (a ^ (-α) / (α - 1))) := by
    simpa using hF_over_H.add hlo_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hint_ev,
      tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF),
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually (regularServiceTail_pos hF)]
      with n hn hint hFn hFn1
    have hHn_pos : 0 < H F (n : ℝ) := mul_pos (by exact_mod_cast hn) hFn
    have hHn1_pos : 0 < H F ((n + 1 : ℕ) : ℝ) := by
      unfold H; exact mul_pos (by positivity) (by simpa only [Nat.cast_add, Nat.cast_one] using hFn1)
    have hle := (hsum_int n hn hint).1
    rw [div_mul_div_cancel₀ hHn1_pos.ne']
    exact div_le_div_of_nonneg_right hle hHn_pos.le
  · filter_upwards [eventually_ge_atTop 1, hint_ev,
      tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF),
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually (regularServiceTail_pos hF)]
      with n hn hint hFn hFn1
    have hHn_pos : 0 < H F (n : ℝ) := mul_pos (by exact_mod_cast hn) hFn
    have hHn1_pos : 0 < H F ((n + 1 : ℕ) : ℝ) := by
      unfold H; exact mul_pos (by positivity) (by simpa only [Nat.cast_add, Nat.cast_one] using hFn1)
    have hle := (hsum_int n hn hint).2
    rw [div_mul_div_cancel₀ hHn1_pos.ne', ← add_div]
    exact div_le_div_of_nonneg_right hle hHn_pos.le

/-- Exact ordered-age weight asymptotic (`paper/long-ages.tex`, `\eqref{eq:weight}`):
    `F(a * n) * ∑_{v : OrderedAbove (m - 1) n} ∏ F(a * v j) ~ b_m * a^(-m α) * H(n)^m / n`. -/
theorem orderedAgeWeight_asymp {F : ℝ → ℝ} {α a : ℝ} {m : ℕ}
    (hα : 1 < α) (ha : 0 < a) (hm : 1 ≤ m)
    (hanti : Antitone F) (hF_nn : ∀ t, 0 ≤ F t) (hF : RegularServiceTail α F) :
    Tendsto (fun n : ℕ =>
      (F (a * (n : ℝ)) * ∑' v : OrderedAbove (m - 1) n, ∏ j : Fin (m - 1), F (a * (v.1 j : ℝ))) /
        (H F (n : ℝ) ^ m / (n : ℝ)))
      atTop (𝓝 (bm m (α - 1) * a ^ (-(m : ℝ) * α))) := by
  have hβ : 0 < α - 1 := by linarith
  have hsum_F : Summable (fun i : ℕ => F (a * (i : ℝ))) := by
    obtain ⟨C, _, hev⟩ := riemann_tail_sum_O_H hα ha hanti hF_nn hF
    rcases eventually_atTop.mp hev with ⟨x₀, hx₀⟩
    set M : ℕ := ⌈max x₀ 1⌉₊
    have hM_le : x₀ ≤ (M : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hlt_top : (∑' d : ℕ, ENNReal.ofReal (F (a * ((M : ℝ) + ((d + 1 : ℕ) : ℝ))))) < ∞ :=
      lt_of_le_of_lt (hx₀ (M : ℝ) hM_le) ENNReal.ofReal_lt_top
    have hsum_shift : Summable (fun d : ℕ => F (a * ((M + 1 + d : ℕ) : ℝ))) := by
      refine summable_of_ofReal_tsum_lt_top (fun _ => hF_nn _) ?_
      convert hlt_top using 1
      congr 1; ext d; congr 3; push_cast; ring
    exact (summable_nat_add_iff (M + 1)).mp (hsum_shift.congr fun d => by congr 2; push_cast; ring)
  -- Ratio F(a*n) / F(n) → a^(-α)
  have hFa_lim : Tendsto (fun n : ℕ => F (a * (n : ℝ)) / F (n : ℝ)) atTop (𝓝 (a ^ (-α))) :=
    (regularServiceTail_ratio hF ha).comp tendsto_natCast_atTop_atTop
  -- Case m = 1 vs m ≥ 2
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.sub_self, bm, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one, one_mul,
      neg_mul, one_mul, pow_one]
    refine hFa_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
      with n hn hFn
    have huniq : (∑' v : OrderedAbove 0 n, ∏ j : Fin 0, F (a * (v.1 j : ℝ))) = 1 := by
      haveI : Unique (OrderedAbove 0 n) :=
        ⟨⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩, fun v => Subtype.ext (funext fun i => i.elim0)⟩
      rw [tsum_fintype]; simp
    rw [huniq, mul_one]
    unfold H
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [mul_div_cancel_left₀ _ hn_ne]
  · have hr : 1 ≤ m - 1 := by omega
    set r : ℕ := m - 1
    have hr_add : r + 1 = m := Nat.sub_add_cancel hm
    have hS_lim := tail_sum_asymp hα ha hanti hF_nn hF
    -- Show (∑' v : OrderedAbove r n, ∏ F(a * v j)) / H(n)^r → (a^(-α) / β)^r / r!
    have hW_lim : Tendsto (fun n : ℕ =>
        (∑' v : OrderedAbove r n, ∏ j : Fin r, F (a * (v.1 j : ℝ))) / H F (n : ℝ) ^ r)
        atTop (𝓝 ((a ^ (-α) / (α - 1)) ^ r / (r.factorial : ℝ))) := by
      have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hhi_lim : Tendsto (fun n : ℕ =>
          ((∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) / H F (n : ℝ)) ^ r / (r.factorial : ℝ))
          atTop (𝓝 ((a ^ (-α) / (α - 1)) ^ r / (r.factorial : ℝ))) :=
        (hS_lim.pow r).div_const (r.factorial : ℝ)
      have herr_lim : Tendsto (fun n : ℕ =>
          ((r * r : ℕ) : ℝ) * (F (a * ((n + 1 : ℕ) : ℝ)) / H F (n : ℝ)) *
          ((∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) / H F (n : ℝ)) ^ (r - 1) / (r.factorial : ℝ))
          atTop (𝓝 0) := by
        have hF_over_H : Tendsto (fun n : ℕ => F (a * ((n + 1 : ℕ) : ℝ)) / H F (n : ℝ)) atTop (𝓝 0) := by
          have hdom : Tendsto (fun n : ℕ => (F (a * (n : ℝ)) / F (n : ℝ)) * (1 / (n : ℝ))) atTop (𝓝 0) := by
            simpa only [mul_zero] using hFa_lim.mul
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          refine squeeze_zero' ?_ ?_ hdom
          · filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
              with n hn hFn
            exact div_nonneg (hF_nn _) (mul_nonneg (Nat.cast_nonneg _) hFn.le)
          · filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
              with n hn hFn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hle : F (a * ((n + 1 : ℕ) : ℝ)) ≤ F (a * (n : ℝ)) :=
              hanti (mul_le_mul_of_nonneg_left (by push_cast; linarith) ha.le)
            unfold H
            calc F (a * ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) * F (n : ℝ))
                ≤ F (a * (n : ℝ)) / ((n : ℝ) * F (n : ℝ)) := div_le_div_of_nonneg_right hle (by positivity)
              _ = (F (a * (n : ℝ)) / F (n : ℝ)) * (1 / (n : ℝ)) := by ring
        simpa using ((hF_over_H.const_mul ((r * r : ℕ) : ℝ)).mul (hS_lim.pow (r - 1))).div_const (r.factorial : ℝ)
      have hlo_lim : Tendsto (fun n : ℕ =>
          ((∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) / H F (n : ℝ)) ^ r / (r.factorial : ℝ) -
          ((r * r : ℕ) : ℝ) * (F (a * ((n + 1 : ℕ) : ℝ)) / H F (n : ℝ)) *
          ((∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) / H F (n : ℝ)) ^ (r - 1) / (r.factorial : ℝ))
          atTop (𝓝 ((a ^ (-α) / (α - 1)) ^ r / (r.factorial : ℝ))) := by
        simpa using hhi_lim.sub herr_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
          with n hn hFn
        have hHn_pos : 0 < H F (n : ℝ) := mul_pos (by exact_mod_cast hn) hFn
        have hbd := (orderedAbove_prod_bounds (r := r) (n := n) (f := fun i => F (a * (i : ℝ)))
          (fun _ => hF_nn _) (fun i₁ i₂ h => hanti (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha.le)) hsum_F).2.2 hr
        have hdiv := div_le_div_of_nonneg_right hbd (mul_pos hfact_pos (pow_pos hHn_pos r)).le
        have hpow_split : H F (n : ℝ) ^ r = H F (n : ℝ) * H F (n : ℝ) ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
        calc _ = ((∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) ^ r -
              ((r * r : ℕ) : ℝ) * F (a * ((n + 1 : ℕ) : ℝ)) * (∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) ^ (r - 1)) /
              ((r.factorial : ℝ) * H F (n : ℝ) ^ r) := by
                rw [div_pow, div_pow]; field_simp [hfact_pos.ne', hHn_pos.ne']
                rw [hpow_split]; ring
          _ ≤ ((r.factorial : ℝ) * ∑' v : OrderedAbove r n, ∏ j : Fin r, F (a * (v.1 j : ℝ))) /
              ((r.factorial : ℝ) * H F (n : ℝ) ^ r) := hdiv
          _ = (∑' v : OrderedAbove r n, ∏ j : Fin r, F (a * (v.1 j : ℝ))) / H F (n : ℝ) ^ r := by
                rw [mul_div_mul_left _ _ hfact_pos.ne']
      · filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
          with n hn hFn
        have hHn_pos : 0 < H F (n : ℝ) := mul_pos (by exact_mod_cast hn) hFn
        have hbd := (orderedAbove_prod_bounds (r := r) (n := n) (f := fun i => F (a * (i : ℝ)))
          (fun _ => hF_nn _) (fun i₁ i₂ h => hanti (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha.le)) hsum_F).2.1
        have hdiv := div_le_div_of_nonneg_right hbd (mul_pos hfact_pos (pow_pos hHn_pos r)).le
        calc (∑' v : OrderedAbove r n, ∏ j : Fin r, F (a * (v.1 j : ℝ))) / H F (n : ℝ) ^ r
            = ((r.factorial : ℝ) * ∑' v : OrderedAbove r n, ∏ j : Fin r, F (a * (v.1 j : ℝ))) /
                ((r.factorial : ℝ) * H F (n : ℝ) ^ r) := (mul_div_mul_left _ _ hfact_pos.ne').symm
          _ ≤ (∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) ^ r / ((r.factorial : ℝ) * H F (n : ℝ) ^ r) := hdiv
          _ = ((∑' d : ℕ, F (a * ((n + 1 + d : ℕ) : ℝ))) / H F (n : ℝ)) ^ r / (r.factorial : ℝ) := by
                rw [div_pow]; ring
    have hprod := hFa_lim.mul hW_lim
    have hlim_eq : a ^ (-α) * ((a ^ (-α) / (α - 1)) ^ r / (r.factorial : ℝ)) =
        bm m (α - 1) * a ^ (-(m : ℝ) * α) := by
      unfold bm
      rw [div_pow, ← Real.rpow_natCast (a ^ (-α)) r, ← Real.rpow_mul ha.le]
      have hpow_comb : a ^ (-α) * a ^ (-α * (r : ℝ)) = a ^ (-(m : ℝ) * α) := by
        rw [← Real.rpow_add ha]
        congr 1
        have hm_eq : (m : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hr_add.symm
        rw [hm_eq]; ring
      calc a ^ (-α) * (a ^ (-α * (r : ℝ)) / (α - 1) ^ r / (r.factorial : ℝ))
          = (1 / ((r.factorial : ℝ) * (α - 1) ^ r)) * (a ^ (-α) * a ^ (-α * (r : ℝ))) := by ring
        _ = (1 / ((r.factorial : ℝ) * (α - 1) ^ r)) * a ^ (-(m : ℝ) * α) := by rw [hpow_comb]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
      with n hn hFn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hpow : H F (n : ℝ) ^ m / (n : ℝ) = F (n : ℝ) * H F (n : ℝ) ^ r := by
      rw [← hr_add, pow_succ']; unfold H; field_simp [hn_ne]
    rw [hpow]; ring

/-- Uniform tail-slice gain for `i_1 > K * n` (`paper/long-ages.tex`, Subsection 3.1):
    for `m ≥ 2` and `δ > 0`, there exist `C > 0` and `n₀` independent of `K ≥ 2` such that
    for all `K ≥ 2` and `n ≥ n₀`, the weight with `v 0 > K * n` is at most
    `C * K^(-(α - 1)/2) * H(n)^m / n`. -/
theorem orderedAgeWeight_gt_K_le {F : ℝ → ℝ} {α δ : ℝ} {m : ℕ}
    (hα : 1 < α) (hδ : 0 < δ) (hm : 2 ≤ m)
    (hanti : Antitone F) (hF_nn : ∀ t, 0 ≤ F t) (hF : RegularServiceTail α F) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ K : ℝ, 2 ≤ K → ∀ n : ℕ, n₀ ≤ n →
      F (δ * (n : ℝ)) * (∑' v : OrderedAbove (m - 1) n,
        if K * (n : ℝ) < (v.1 ⟨0, by omega⟩ : ℝ) then ∏ j : Fin (m - 1), F (δ * (v.1 j : ℝ)) else 0) ≤
        C * K ^ (-(α - 1) / 2) * (H F (n : ℝ) ^ m / (n : ℝ)) := by
  have hr : 1 ≤ m - 1 := by omega
  set r : ℕ := m - 1
  have hr_add : r + 1 = m := Nat.sub_add_cancel (by omega)
  have hβ : 0 < α - 1 := by linarith
  set ζ : ℝ := (α - 1) / 2
  have hζ : 0 < ζ := by dsimp only [ζ]; linarith
  obtain ⟨y₀, hy₀_pos, _, _, C_pot, hC_pot_pos, hpot⟩ := regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  -- Summability of i ↦ F (δ * i)
  have hsum_F : Summable (fun i : ℕ => F (δ * (i : ℝ))) := by
    obtain ⟨C, _, hev⟩ := riemann_tail_sum_O_H hα hδ hanti hF_nn hF
    rcases eventually_atTop.mp hev with ⟨x₀, hx₀⟩
    set M : ℕ := ⌈max x₀ 1⌉₊
    have hlt_top : (∑' d : ℕ, ENNReal.ofReal (F (δ * ((M : ℝ) + ((d + 1 : ℕ) : ℝ))))) < ∞ :=
      lt_of_le_of_lt (hx₀ (M : ℝ) (le_trans (le_max_left _ _) (Nat.le_ceil _))) ENNReal.ofReal_lt_top
    have hsum_shift : Summable (fun d : ℕ => F (δ * ((M + 1 + d : ℕ) : ℝ))) := by
      refine summable_of_ofReal_tsum_lt_top (fun _ => hF_nn _) ?_
      convert hlt_top using 1; congr 1; ext d; congr 3; push_cast; ring
    exact (summable_nat_add_iff (M + 1)).mp (hsum_shift.congr fun d => by congr 2; push_cast; ring)
  -- Uniform upper bounds: F(δ n) ≤ C₁ F(n), S(n) ≤ C₂ H(n), and for any y ≥ n₀, ∑_{i > y} F(δ i) ≤ C₂ H(y)
  have hFδ_ev : ∀ᶠ n : ℕ in atTop, F (δ * (n : ℝ)) ≤ (2 * δ ^ (-α)) * F (n : ℝ) := by
    have h1 := ((regularServiceTail_ratio hF hδ).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by linarith [Real.rpow_pos_of_pos hδ (-α)] : δ ^ (-α) < 2 * δ ^ (-α)))
    filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)] with n hn hFn
    exact ((div_lt_iff₀ hFn).mp hn).le
  have hS_ev : ∀ᶠ n : ℕ in atTop,
      (∑' d : ℕ, F (δ * ((n + 1 + d : ℕ) : ℝ))) ≤ (2 * δ ^ (-α) / (α - 1)) * H F (n : ℝ) := by
    have hpos0 : 0 < δ ^ (-α) / (α - 1) := div_pos (Real.rpow_pos_of_pos hδ (-α)) hβ
    have h1 := (tail_sum_asymp hα hδ hanti hF_nn hF).eventually
      (gt_mem_nhds (by linarith : δ ^ (-α) / (α - 1) < 2 * (δ ^ (-α) / (α - 1))))
    filter_upwards [h1, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
      with n hn hn1 hFn
    have hHn : 0 < H F (n : ℝ) := mul_pos (by exact_mod_cast hn1) hFn
    have hle := ((div_lt_iff₀ hHn).mp hn).le
    calc _ ≤ (2 * (δ ^ (-α) / (α - 1))) * H F (n : ℝ) := hle
      _ = (2 * δ ^ (-α) / (α - 1)) * H F (n : ℝ) := by ring
  rcases eventually_atTop.mp (hFδ_ev.and (hS_ev.and (tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF))))
    with ⟨N₁, hN₁⟩
  set n₀ : ℕ := max N₁ (max (⌈y₀⌉₊ + 1) 2)
  set C_S : ℝ := 2 * δ ^ (-α) / (α - 1)
  have hC_S_pos : 0 < C_S := by dsimp only [C_S]; positivity
  set C : ℝ := (2 * δ ^ (-α)) * (C_S * (2 ^ α * C_pot)) * C_S ^ (r - 1) / ((r - 1).factorial : ℝ)
  refine ⟨C, by positivity, n₀, fun K hK n hn => ?_⟩
  have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_y0 : y₀ ≤ (n : ℝ) := le_trans (Nat.le_ceil y₀)
    (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))))
  have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases hN₁ n hn_N1 with ⟨hFδ_n, hS_n, hFn_pos⟩
  have hHn_pos : 0 < H F (n : ℝ) := mul_pos hn_pos hFn_pos
  -- Bound S_K ≤ ∑_{d ≥ 0} F(δ * (⌊K n⌋₊ + 1 + d)) ≤ C_S * H(⌊K n⌋₊)
  set M : ℕ := ⌊K * (n : ℝ)⌋₊
  have hM_ge_n : n ≤ M := by
    have h1 : (n : ℝ) ≤ K * (n : ℝ) := by nlinarith
    exact Nat.le_floor h1
  have hM_N1 : N₁ ≤ M := hn_N1.trans hM_ge_n
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hn_pos (by exact_mod_cast hM_ge_n)
  have hM_ge_half : (K / 2) * (n : ℝ) ≤ (M : ℝ) := by
    have hfl : K * (n : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    nlinarith
  have hS_K_le : (∑' d : ℕ, if K * (n : ℝ) < ((n + 1 + d : ℕ) : ℝ) then F (δ * ((n + 1 + d : ℕ) : ℝ)) else 0) ≤
      C_S * H F (M : ℝ) := by
    have hsub_sum : (∑' d : ℕ, if K * (n : ℝ) < ((n + 1 + d : ℕ) : ℝ) then F (δ * ((n + 1 + d : ℕ) : ℝ)) else 0) ≤
        ∑' d : ℕ, F (δ * ((M + 1 + d : ℕ) : ℝ)) := by
      have h1 : (∑' d : ℕ, if K * (n : ℝ) < ((n + 1 + d : ℕ) : ℝ) then F (δ * ((n + 1 + d : ℕ) : ℝ)) else 0) =
          ∑' d : ℕ, if M - n ≤ d then F (δ * ((n + 1 + d : ℕ) : ℝ)) else 0 := by
        congr 1; ext d
        have hiff : K * (n : ℝ) < ((n + 1 + d : ℕ) : ℝ) ↔ M - n ≤ d := by
          have hfl : M < n + 1 + d ↔ K * (n : ℝ) < ((n + 1 + d : ℕ) : ℝ) :=
            (Nat.floor_lt (by positivity : 0 ≤ K * (n : ℝ)))
          rw [← hfl]; omega
        exact if_congr hiff rfl rfl
      rw [h1]
      have hshift : (∑' d : ℕ, if M - n ≤ d then F (δ * ((n + 1 + d : ℕ) : ℝ)) else 0) =
          ∑' d : ℕ, F (δ * ((M + 1 + d : ℕ) : ℝ)) := by
        have hrange : Set.range (fun d : ℕ => M - n + d) = {d : ℕ | M - n ≤ d} := by
          ext d; simp only [Set.mem_range, Set.mem_setOf_eq]
          exact ⟨by rintro ⟨k, rfl⟩; omega, fun h => ⟨d - (M - n), by omega⟩⟩
        have hind : (∑' d : ℕ, if M - n ≤ d then F (δ * ((n + 1 + d : ℕ) : ℝ)) else 0) =
            ∑' d : ℕ, Set.indicator (Set.range (fun k : ℕ => M - n + k))
              (fun d => F (δ * ((n + 1 + d : ℕ) : ℝ))) d := by
          congr 1; ext d; rw [hrange]; simp [Set.indicator_apply]
        rw [hind, tsum_indicator_range_eq' (fun a b h => by omega)]
        congr 1; ext d; congr 2; exact_mod_cast (by omega : n + 1 + (M - n + d) = M + 1 + d)
      exact hshift.le
    exact hsub_sum.trans (hN₁ M hM_N1).2.1
  -- Potter bound on H F M / H F n ≤ 2^α * C_pot * K^(-(α - 1)/2)
  have hHM_le : H F (M : ℝ) ≤ (2 ^ α * C_pot) * K ^ (-(α - 1) / 2) * H F (n : ℝ) := by
    have hM_le_Kn : (M : ℝ) ≤ K * (n : ℝ) := Nat.floor_le (by positivity)
    have hHM_1 : H F (M : ℝ) ≤ (K * (n : ℝ)) * F ((K / 2) * (n : ℝ)) := by
      unfold H; exact mul_le_mul hM_le_Kn (hanti hM_ge_half) (hF_nn _) (by positivity)
    have hpot_K := (hpot (n : ℝ) hn_y0 (K / 2) (by linarith)).2
    have hF_K2 : F ((K / 2) * (n : ℝ)) ≤ C_pot * (K / 2) ^ (-α + ζ) * F (n : ℝ) := (div_le_iff₀ hFn_pos).mp hpot_K
    have hK2_pow : K * (K / 2) ^ (-α + ζ) = 2 ^ (α - ζ) * K ^ (-(α - 1) / 2) := by
      have hK_pos : 0 < K := by linarith
      rw [Real.div_rpow hK_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-α + ζ) = α - ζ by ring]
      have hK_comb : K * K ^ (-α + ζ) = K ^ (-(α - 1) / 2) := by
        rw [← Real.rpow_one_add' hK_pos.le (by dsimp only [ζ]; linarith)]
        congr 1; dsimp only [ζ]; ring
      calc K * (K ^ (-α + ζ) * 2 ^ (α - ζ)) = 2 ^ (α - ζ) * (K * K ^ (-α + ζ)) := by ring
        _ = 2 ^ (α - ζ) * K ^ (-(α - 1) / 2) := by rw [hK_comb]
    have h2_le : (2 : ℝ) ^ (α - ζ) ≤ 2 ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc H F (M : ℝ) ≤ (K * (n : ℝ)) * (C_pot * (K / 2) ^ (-α + ζ) * F (n : ℝ)) :=
          hHM_1.trans (mul_le_mul_of_nonneg_left hF_K2 (by positivity))
      _ = C_pot * (K * (K / 2) ^ (-α + ζ)) * H F (n : ℝ) := by unfold H; ring
      _ = (2 ^ (α - ζ) * C_pot) * K ^ (-(α - 1) / 2) * H F (n : ℝ) := by rw [hK2_pow]; ring
      _ ≤ (2 ^ α * C_pot) * K ^ (-(α - 1) / 2) * H F (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hC_pot_pos.le)
            (Real.rpow_nonneg (by linarith) _)) hHn_pos.le
  have hcomb := orderedAbove_gt_K_bound (r := r) (n := n) (by omega : 0 < r) (K := K) (f := fun i => F (δ * (i : ℝ)))
    (fun _ => hF_nn _) (fun i₁ i₂ h => hanti (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hδ.le)) hsum_F
  have hpow_H : H F (n : ℝ) ^ m / (n : ℝ) = F (n : ℝ) * H F (n : ℝ) ^ r := by
    rw [← hr_add, pow_succ']; unfold H; field_simp [hn_pos.ne']
  rw [hpow_H]
  have hpow_r : H F (n : ℝ) ^ r = H F (n : ℝ) * H F (n : ℝ) ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  calc F (δ * (n : ℝ)) * (∑' v : OrderedAbove r n,
          if K * (n : ℝ) < (v.1 ⟨0, hr⟩ : ℝ) then ∏ j : Fin r, F (δ * (v.1 j : ℝ)) else 0)
      ≤ ((2 * δ ^ (-α)) * F (n : ℝ)) *
          ((C_S * ((2 ^ α * C_pot) * K ^ (-(α - 1) / 2) * H F (n : ℝ))) *
            (C_S * H F (n : ℝ)) ^ (r - 1) / ((r - 1).factorial : ℝ)) := by
        refine mul_le_mul hFδ_n (hcomb.trans ?_) (tsum_nonneg fun _ => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hF_nn _; exact le_rfl]) (by positivity)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (hS_K_le.trans (mul_le_mul_of_nonneg_left hHM_le hC_S_pos.le))
          (pow_le_pow_left₀ (tsum_nonneg fun _ => hF_nn _) hS_n _)
          (pow_nonneg (tsum_nonneg fun _ => hF_nn _) _) (by positivity)
    _ = C * K ^ (-(α - 1) / 2) * (F (n : ℝ) * (H F (n : ℝ) * H F (n : ℝ) ^ (r - 1))) := by
        rw [mul_pow]; dsimp only [C]; ring
    _ = C * K ^ (-(α - 1) / 2) * (F (n : ℝ) * H F (n : ℝ) ^ r) := by rw [← hpow_r]

/-- Summation of tail weights (`paper/long-ages.tex`, Subsection 3.1):
    for any `j ≥ 1`, `∑_{n > y} H(n)^j / n = O(H(y)^j)`. -/
theorem sum_H_pow_div_n_O_H_pow {F : ℝ → ℝ} {α : ℝ} {j : ℕ}
    (hα : 1 < α) (hj : 1 ≤ j)
    (hanti : Antitone F) (hF_nn : ∀ t, 0 ≤ F t) (hF : RegularServiceTail α F) :
    ∃ C > 0, ∀ᶠ y : ℝ in atTop,
      Summable (fun n : ℕ => if y < (n : ℝ) then H F (n : ℝ) ^ j / (n : ℝ) else 0) ∧
      (∑' n : ℕ, if y < (n : ℝ) then H F (n : ℝ) ^ j / (n : ℝ) else 0) ≤ C * H F y ^ j := by
  set β : ℝ := α - 1
  have hβ : 0 < β := by dsimp only [β]; linarith
  set ζ : ℝ := β / 2
  have hζ : 0 < ζ := by dsimp only [ζ]; linarith
  obtain ⟨y₀, hy₀_pos, _, _, C₂, hC₂_pos, hpot⟩ := regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  set γ : ℝ := (j : ℝ) * (β / 2)
  have hγ : 0 < γ := mul_pos (by exact_mod_cast hj) (by positivity)
  set C : ℝ := C₂ ^ j * (1 + 1 / γ)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max y₀ 1), regularServiceTail_pos hF] with y hy hFy
  have hy_y0 : y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hHy_pos : 0 < H F y := mul_pos hy_pos hFy
  -- Pointwise Potter bound for n > y: H(n)^j / n ≤ C₂^j * H(y)^j * y^γ * n^(-1 - γ)
  have hpt : ∀ n : ℕ, (if y < (n : ℝ) then H F (n : ℝ) ^ j / (n : ℝ) else 0) ≤
      if y < (n : ℝ) then (C₂ ^ j * H F y ^ j * y ^ γ) * (n : ℝ) ^ (-1 - γ) else 0 := fun n => by
    split_ifs with hgt
    · have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hy_pos hgt
      have hpot_n := (hpot y hy_y0 ((n : ℝ) / y) ((one_le_div hy_pos).mpr hgt.le)).2
      rw [div_mul_cancel₀ _ hy_pos.ne'] at hpot_n
      have hFn_le : F (n : ℝ) ≤ C₂ * ((n : ℝ) / y) ^ (-α + ζ) * F y := (div_le_iff₀ hFy).mp hpot_n
      have hHn_le : H F (n : ℝ) ≤ C₂ * ((n : ℝ) / y) ^ (-(β / 2)) * H F y := by
        unfold H
        have hpow : ((n : ℝ) / y) * ((n : ℝ) / y) ^ (-α + ζ) = ((n : ℝ) / y) ^ (-(β / 2)) := by
          rw [← Real.rpow_one_add' (div_nonneg hn_pos.le hy_pos.le) (by dsimp only [ζ, β]; linarith)]
          congr 1; dsimp only [ζ, β]; ring
        calc (n : ℝ) * F (n : ℝ) ≤ (n : ℝ) * (C₂ * ((n : ℝ) / y) ^ (-α + ζ) * F y) :=
              mul_le_mul_of_nonneg_left hFn_le hn_pos.le
          _ = C₂ * (((n : ℝ) / y) * ((n : ℝ) / y) ^ (-α + ζ)) * (y * F y) := by field_simp [hy_pos.ne']
          _ = C₂ * ((n : ℝ) / y) ^ (-(β / 2)) * (y * F y) := by rw [hpow]
      have hHnj : H F (n : ℝ) ^ j ≤ C₂ ^ j * (y ^ γ * (n : ℝ) ^ (-γ)) * H F y ^ j := by
        have h1 := pow_le_pow_left₀ (mul_nonneg hn_pos.le (hF_nn _)) hHn_le j
        conv_rhs at h1 =>
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (((n : ℝ) / y) ^ (-(β / 2))) j,
            ← Real.rpow_mul (div_nonneg hn_pos.le hy_pos.le),
            show -(β / 2) * (j : ℝ) = -γ by dsimp only [γ]; ring,
            Real.div_rpow hn_pos.le hy_pos.le, div_eq_mul_inv, ← Real.rpow_neg hy_pos.le, neg_neg,
            mul_comm ((n : ℝ) ^ (-γ))]
        exact h1
      have hpow_n : (n : ℝ) ^ (-γ) / (n : ℝ) = (n : ℝ) ^ (-1 - γ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
      calc H F (n : ℝ) ^ j / (n : ℝ)
          ≤ (C₂ ^ j * (y ^ γ * (n : ℝ) ^ (-γ)) * H F y ^ j) / (n : ℝ) :=
            div_le_div_of_nonneg_right hHnj hn_pos.le
        _ = (C₂ ^ j * H F y ^ j * y ^ γ) * ((n : ℝ) ^ (-γ) / (n : ℝ)) := by ring
        _ = (C₂ ^ j * H F y ^ j * y ^ γ) * (n : ℝ) ^ (-1 - γ) := by rw [hpow_n]
    · exact le_rfl
  -- Summability and integral bound on ∑_{n > y} n^(-1 - γ) ≤ y^(-γ) * (1 + 1 / γ)
  have hsum_p : Summable (fun n : ℕ => if y < (n : ℝ) then (n : ℝ) ^ (-1 - γ) else 0) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + γ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg _) _; exact le_rfl])
      (fun n => ?_) hbase
    split_ifs with hgt
    · rw [← Real.rpow_neg (Nat.cast_nonneg _), show -(1 + γ) = -1 - γ by ring]
    · exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsum_rhs : Summable (fun n : ℕ => if y < (n : ℝ) then (C₂ ^ j * H F y ^ j * y ^ γ) * (n : ℝ) ^ (-1 - γ) else 0) :=
    (hsum_p.mul_left (C₂ ^ j * H F y ^ j * y ^ γ)).congr fun n => by split_ifs <;> ring
  have hsum_lhs : Summable (fun n : ℕ => if y < (n : ℝ) then H F (n : ℝ) ^ j / (n : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _); exact le_rfl])
      hpt hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  have htsum_le := Summable.tsum_le_tsum hpt hsum_lhs hsum_rhs
  have hfac : (∑' n : ℕ, if y < (n : ℝ) then (C₂ ^ j * H F y ^ j * y ^ γ) * (n : ℝ) ^ (-1 - γ) else 0) =
      (C₂ ^ j * H F y ^ j * y ^ γ) * ∑' n : ℕ, if y < (n : ℝ) then (n : ℝ) ^ (-1 - γ) else 0 := by
    rw [← tsum_mul_left]; congr 1; ext n; split_ifs <;> ring
  rw [hfac] at htsum_le
  -- Bound ∑_{n > y} n^(-1 - γ) ≤ y^(-γ) + ∫_y^∞ u^(-1 - γ) du = (1 + 1/γ) * y^(-γ)
  set N : ℕ := ⌊y⌋₊
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hy1 |>.ne')
  have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hsum_tail_eq : (∑' n : ℕ, if y < (n : ℝ) then (n : ℝ) ^ (-1 - γ) else 0) =
      ∑' d : ℕ, ((N + 1 + d : ℕ) : ℝ) ^ (-1 - γ) := by
    have hrange : Set.range (fun d : ℕ => N + 1 + d) = {n : ℕ | y < (n : ℝ)} := by
      ext n; simp only [Set.mem_range, Set.mem_setOf_eq]
      constructor
      · rintro ⟨d, rfl⟩
        exact lt_of_lt_of_le (Nat.lt_floor_add_one y) (by exact_mod_cast (by omega : N + 1 ≤ N + 1 + d))
      · intro hgt
        have hN1 : N + 1 ≤ n := by
          have : N < n := (Nat.floor_lt hy_pos.le).mpr hgt
          omega
        exact ⟨n - (N + 1), by omega⟩
    have hind : (∑' n : ℕ, if y < (n : ℝ) then (n : ℝ) ^ (-1 - γ) else 0) =
        ∑' n : ℕ, Set.indicator (Set.range (fun d : ℕ => N + 1 + d)) (fun n : ℕ => (n : ℝ) ^ (-1 - γ)) n := by
      congr 1; ext n; rw [hrange]; simp [Set.indicator_apply]
    rw [hind, tsum_indicator_range_eq' (fun a b h => by omega)]
  have hsum_p_bd : (∑' d : ℕ, ((N + 1 + d : ℕ) : ℝ) ^ (-1 - γ)) ≤ (1 + 1 / γ) * y ^ (-γ) := by
    have hsum_d : Summable (fun d : ℕ => ((N + 1 + d : ℕ) : ℝ) ^ (-1 - γ)) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + γ))⁻¹) := Real.summable_nat_rpow_inv.mpr (by linarith)
      exact (h1.comp_injective (show Function.Injective (fun d : ℕ => N + 1 + d) from fun a b h => by dsimp only at h; omega)).congr
        fun d => by dsimp only [Function.comp_def]; rw [← Real.rpow_neg (Nat.cast_nonneg _), show -(1 + γ) = -1 - γ by ring]
    rw [hsum_d.tsum_eq_zero_add, Nat.add_zero]
    have h0 : ((N + 1 : ℕ) : ℝ) ^ (-1 - γ) ≤ y ^ (-γ) := by
      have hy_lt : y ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one y).le
      calc ((N + 1 : ℕ) : ℝ) ^ (-1 - γ) ≤ y ^ (-1 - γ) :=
            Real.rpow_le_rpow_of_nonpos hy_pos hy_lt (by linarith)
        _ ≤ y ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    -- Tail ∑_{d ≥ 0} (N + 1 + d + 1)^(-1 - γ) ≤ ∫_{N+1}^∞ u^(-1 - γ) du ≤ ∫_y^∞ u^(-1 - γ) du = y^(-γ) / γ
    have hint_y : IntegrableOn (fun u : ℝ => u ^ (-1 - γ)) (Set.Ioi ((N + 1 : ℕ) : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
    have hdecomp : Set.Ioi ((N + 1 : ℕ) : ℝ) = ⋃ d : ℕ, Set.Ioc ((N + 1 + d : ℕ) : ℝ) ((N + 1 + d + 1 : ℕ) : ℝ) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hu
        set d : ℕ := ⌈u - ((N + 1 : ℕ) : ℝ)⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈u - ((N + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
        refine ⟨d, ?_, ?_⟩
        · have hlt := Nat.lt_ceil.mp (show d < ⌈u - ((N + 1 : ℕ) : ℝ)⌉₊ by dsimp only [d]; omega)
          push_cast at hlt ⊢; linarith
        · have hle : u - ((N + 1 : ℕ) : ℝ) ≤ (⌈u - ((N + 1 : ℕ) : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          have hd1 : d + 1 = ⌈u - ((N + 1 : ℕ) : ℝ)⌉₊ := by dsimp only [d]; omega
          have hd1' : ((N + 1 + d + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + (⌈u - ((N + 1 : ℕ) : ℝ)⌉₊ : ℝ) := by
            rw [← hd1]; push_cast; ring
          linarith
      · rintro ⟨d, h1, _⟩; push_cast at h1 ⊢; linarith
    have hdisj : Pairwise (Function.onFun Disjoint fun d : ℕ => Set.Ioc ((N + 1 + d : ℕ) : ℝ) ((N + 1 + d + 1 : ℕ) : ℝ)) := by
      intro d₁ d₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro u hu₁ hu₂
      simp only [Set.mem_Ioc] at hu₁ hu₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((N + 1 + d₁ + 1 : ℕ) : ℝ) ≤ ((N + 1 + d₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 + d₁ + 1 ≤ N + 1 + d₂)
        linarith
      · have : ((N + 1 + d₂ + 1 : ℕ) : ℝ) ≤ ((N + 1 + d₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 + d₂ + 1 ≤ N + 1 + d₁)
        linarith
    have hpiece : ∀ d : ℕ, ((N + 1 + (d + 1) : ℕ) : ℝ) ^ (-1 - γ) ≤
        ∫ u in Set.Ioc ((N + 1 + d : ℕ) : ℝ) ((N + 1 + d + 1 : ℕ) : ℝ), u ^ (-1 - γ) := fun d => by
      have hint_d : IntegrableOn (fun u : ℝ => u ^ (-1 - γ))
          (Set.Ioc ((N + 1 + d : ℕ) : ℝ) ((N + 1 + d + 1 : ℕ) : ℝ)) volume :=
        hint_y.mono_set (by rw [hdecomp]; exact Set.subset_iUnion (fun d' : ℕ => Set.Ioc ((N + 1 + d' : ℕ) : ℝ) ((N + 1 + d' + 1 : ℕ) : ℝ)) d)
      have hvol : volume.real (Set.Ioc ((N + 1 + d : ℕ) : ℝ) ((N + 1 + d + 1 : ℕ) : ℝ)) = 1 := by
        rw [Real.volume_real_Ioc_of_le (by push_cast; linarith)]; push_cast; ring
      have h1 := setIntegral_mono_on
        (integrableOn_const (C := ((N + 1 + (d + 1) : ℕ) : ℝ) ^ (-1 - γ)) (hs := measure_Ioc_lt_top.ne))
        hint_d measurableSet_Ioc
        fun u hu => Real.rpow_le_rpow_of_nonpos (lt_trans (by positivity) hu.1)
          (by rw [show N + 1 + (d + 1) = N + 1 + d + 1 by omega]; exact hu.2) (by linarith)
      rwa [setIntegral_const, smul_eq_mul, hvol, one_mul] at h1
    have hsum_int : Summable (fun d : ℕ => ∫ u in Set.Ioc ((N + 1 + d : ℕ) : ℝ) ((N + 1 + d + 1 : ℕ) : ℝ), u ^ (-1 - γ)) :=
      (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rwa [← hdecomp] : IntegrableOn _ _ _)).summable
    have htail_le : (∑' d : ℕ, ((N + 1 + (d + 1) : ℕ) : ℝ) ^ (-1 - γ)) ≤ (1 / γ) * y ^ (-γ) := by
      have hy_lt : y ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one y).le
      calc (∑' d : ℕ, ((N + 1 + (d + 1) : ℕ) : ℝ) ^ (-1 - γ))
          ≤ ∑' d : ℕ, ∫ u in Set.Ioc ((N + 1 + d : ℕ) : ℝ) ((N + 1 + d + 1 : ℕ) : ℝ), u ^ (-1 - γ) :=
            Summable.tsum_le_tsum hpiece ((summable_nat_add_iff 1).mpr hsum_d) hsum_int
        _ = ∫ u in Set.Ioi ((N + 1 : ℕ) : ℝ), u ^ (-1 - γ) := by
            rw [hdecomp, integral_iUnion (fun _ => measurableSet_Ioc) hdisj (by rwa [← hdecomp])]
        _ = -(((N + 1 : ℕ) : ℝ) ^ (-1 - γ + 1)) / (-1 - γ + 1) :=
            integral_Ioi_rpow_of_lt (a := -1 - γ) (c := ((N + 1 : ℕ) : ℝ)) (by linarith) (by positivity)
        _ = (1 / γ) * ((N + 1 : ℕ) : ℝ) ^ (-γ) := by
            rw [show (-1 - γ + 1 : ℝ) = -γ by ring]; field_simp [hγ.ne']
        _ ≤ (1 / γ) * y ^ (-γ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy_pos hy_lt (by linarith)) (by positivity)
    linarith
  have hcancel : y ^ γ * y ^ (-γ) = 1 := by
    rw [← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero]
  calc (∑' n : ℕ, if y < (n : ℝ) then H F (n : ℝ) ^ j / (n : ℝ) else 0)
      ≤ (C₂ ^ j * H F y ^ j * y ^ γ) * ((1 + 1 / γ) * y ^ (-γ)) :=
        htsum_le.trans (mul_le_mul_of_nonneg_left (by rw [hsum_tail_eq]; exact hsum_p_bd) (by positivity))
    _ = C * H F y ^ j * (y ^ γ * y ^ (-γ)) := by dsimp only [C]; ring
    _ = C * H F y ^ j := by rw [hcancel, mul_one]

/-- Positive-gap upper-deviation bound (`paper/long-ages.tex`, Subsection 3.2):
    for any `ε > 0`, `μ {ω | (1 + ε) * n < ∑_{a ∈ [-n, 0)} A a ω} = O_ε(H(n))`. -/
theorem gap_upper_dev_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ α ε : ℝ}
    (hα : 1 < α) (hε : 0 < ε)
    (hQ : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      μ {ω | (1 + ε) * (n : ℝ) < ∑ a ∈ Finset.Ico (-(n : ℤ)) 0, A a ω} ≤
        ENNReal.ofReal (C * H (tail μ (B 0)) (n : ℝ)) := by
  -- Swap A and B into a QueueInput with service = A (mean 1) and apply chernoff_interval_services!
  -- Actually even simpler: directly prove finite b-th moment of A 0 (since tail A ≤ tail B eventually)
  -- and apply the exact same mgf + Chernoff bound as EnvelopeProb.chernoff_interval_services!
  set b : ℝ := (1 + min α 2) / 2
  have hb1 : 1 < b := by have := lt_min hα (by norm_num : (1 : ℝ) < 2); dsimp only [b]; linarith
  have hb2 : b ≤ 2 := by have := min_le_right α 2; dsimp only [b]; linarith
  have hbα : b < α := by have := min_le_left α 2; have := lt_min hα (by norm_num : (1 : ℝ) < 2); dsimp only [b]; linarith
  -- Finite b-th moment of A 0 via tail A ≤ tail B eventually + integrable_rpow_service
  have hAb_int : Integrable (fun ω => (A 0 ω) ^ b) μ := by
    have hBb := integrable_rpow_service hb1 hbα hQ hF
    obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp
      ((hlight.eventually (gt_mem_nhds one_pos)).and (regularServiceTail_pos hF))
    have hy₀' : ∀ y ≥ max y₀ 1, tail μ (A 0) y ≤ tail μ (B 0) y := fun y hy => by
      rcases hy₀ y (le_trans (le_max_left _ _) hy) with ⟨hlt, hFy⟩
      simpa only [one_mul] using ((div_lt_iff₀ hFy).mp hlt).le
    set y₁ : ℝ := max y₀ 1
    have hy₁_pos : 0 < y₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hA_m : Measurable (fun ω => (A 0 ω) ^ b) := (hQ.measurableA 0).pow_const b
    have hB_m : Measurable (fun ω => (B 0 ω) ^ b) := (hQ.measurableB 0).pow_const b
    refine ⟨hA_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hQ.nonnegativeA 0 |>.mono fun ω h => Real.rpow_nonneg h b)]
    rw [lintegral_eq_lintegral_meas_lt μ (hQ.nonnegativeA 0 |>.mono fun ω h => Real.rpow_nonneg h b) hA_m.aemeasurable]
    have hsplit : (∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < (A 0 ω) ^ b}) =
        (∫⁻ t in Set.Ioc (0 : ℝ) (y₁ ^ b), μ {ω | t < (A 0 ω) ^ b}) +
        (∫⁻ t in Set.Ioi (y₁ ^ b), μ {ω | t < (A 0 ω) ^ b}) := by
      have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (y₁ ^ b) ∪ Set.Ioi (y₁ ^ b) :=
        (Set.Ioc_union_Ioi_eq_Ioi (Real.rpow_nonneg hy₁_pos.le b)).symm
      rw [hu, lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2)]
    rw [hsplit]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · calc (∫⁻ t in Set.Ioc (0 : ℝ) (y₁ ^ b), μ {ω | t < (A 0 ω) ^ b})
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) (y₁ ^ b), (1 : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioc fun t _ => prob_le_one
        _ = volume (Set.Ioc (0 : ℝ) (y₁ ^ b)) := by simp
        _ < ∞ := measure_Ioc_lt_top
    · have hle_B : (∫⁻ t in Set.Ioi (y₁ ^ b), μ {ω | t < (A 0 ω) ^ b}) ≤
          ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < (B 0 ω) ^ b} := by
        refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans
          (lintegral_mono_set (Set.Ioi_subset_Ioi (Real.rpow_nonneg hy₁_pos.le b)))
        have ht_pos : 0 < t := lt_trans (Real.rpow_pos_of_pos hy₁_pos b) ht
        have hy_ge : y₁ ≤ t ^ (1 / b) := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hy₁_pos.le b) (le_of_lt ht) (by positivity : 0 ≤ 1 / b)
          rwa [← Real.rpow_mul hy₁_pos.le, mul_one_div_cancel (by linarith : b ≠ 0), Real.rpow_one] at h1
        have hsetA : μ {ω | t < (A 0 ω) ^ b} = μ {ω | t ^ (1 / b) < A 0 ω} := by
          refine measure_congr ?_
          filter_upwards [hQ.nonnegativeA 0] with ω hA0
          simp only [eq_iff_iff]
          constructor
          · intro h
            have h1 := Real.rpow_lt_rpow ht_pos.le h (by positivity : 0 < 1 / b)
            rwa [← Real.rpow_mul hA0, mul_one_div_cancel (by linarith : b ≠ 0), Real.rpow_one] at h1
          · intro h
            have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg ht_pos.le _) h (by linarith : 0 < b)
            rwa [← Real.rpow_mul ht_pos.le, one_div_mul_cancel (by linarith : b ≠ 0), Real.rpow_one] at h1
        have hsetB : μ {ω | t < (B 0 ω) ^ b} = μ {ω | t ^ (1 / b) < B 0 ω} := by
          refine measure_congr ?_
          filter_upwards [hQ.nonnegativeB 0] with ω hB0
          simp only [eq_iff_iff]
          constructor
          · intro h
            have h1 := Real.rpow_lt_rpow ht_pos.le h (by positivity : 0 < 1 / b)
            rwa [← Real.rpow_mul hB0, mul_one_div_cancel (by linarith : b ≠ 0), Real.rpow_one] at h1
          · intro h
            have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg ht_pos.le _) h (by linarith : 0 < b)
            rwa [← Real.rpow_mul ht_pos.le, one_div_mul_cancel (by linarith : b ≠ 0), Real.rpow_one] at h1
        rw [hsetA, hsetB]
        have htail := hy₀' (t ^ (1 / b)) hy_ge
        unfold tail at htail
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | t ^ (1 / b) < A 0 ω}),
            ← ENNReal.ofReal_toReal (measure_ne_top μ {ω | t ^ (1 / b) < B 0 ω})]
        exact ENNReal.ofReal_le_ofReal htail
      refine lt_of_le_of_lt hle_B ?_
      rw [← lintegral_eq_lintegral_meas_lt μ (hQ.nonnegativeB 0 |>.mono fun ω h => Real.rpow_nonneg h b) hB_m.aemeasurable,
        ← hasFiniteIntegral_iff_ofReal (hQ.nonnegativeB 0 |>.mono fun ω h => Real.rpow_nonneg h b)]
      exact hBb.2
  -- Build QueueInput with constant 1 in the A slot and A in the B slot (ρ = 1), then apply chernoff_interval_services!
  have hQ_swap : QueueInput μ (fun _ _ => (1 : ℝ)) A (1 : ℝ) :=
    { measurableA := fun _ => measurable_const
      measurableB := hQ.measurableA
      independent := by
        have hA_ind : iIndepFun A μ := hQ.independent.precomp (g := Sum.inl) Sum.inl_injective
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets hsets
        let S_r : Finset ℤ := S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
        by_cases h1 : ∀ i : ℤ, Sum.inl i ∈ S → (1 : ℝ) ∈ sets (Sum.inl i)
        · have hpre_eq : (⋂ x ∈ S, Sum.elim (fun _ _ => (1 : ℝ)) A x ⁻¹' sets x) =
              ⋂ j ∈ S_r, A j ⁻¹' sets (Sum.inr j) := by
            ext ω
            simp only [Set.mem_iInter, Set.mem_preimage, S_r, Finset.mem_preimage]
            constructor
            · intro h j hj; exact h (Sum.inr j) hj
            · rintro h (i | j) hx
              · exact h1 i hx
              · exact h j hx
          rw [hpre_eq, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hA_ind S_r
            (sets := fun j => sets (Sum.inr j)) (fun j hj => hsets (Sum.inr j) (Finset.mem_preimage.mp hj))]
          have hprod_eq : (∏ x ∈ S, μ (Sum.elim (fun _ _ => (1 : ℝ)) A x ⁻¹' sets x)) =
              ∏ j ∈ S_r, μ (A j ⁻¹' sets (Sum.inr j)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x.isRight)]
            have hleft1 : (∏ x ∈ S.filter (fun x => ¬x.isRight = true), μ (Sum.elim (fun _ _ => (1 : ℝ)) A x ⁻¹' sets x)) = 1 := by
              refine Finset.prod_eq_one fun x hx => ?_
              rcases x with i | j
              · have hmem := h1 i (Finset.mem_filter.mp hx).1
                have : (fun _ : Ω => (1 : ℝ)) ⁻¹' sets (Sum.inl i) = Set.univ := by ext; simp [hmem]
                simp [this]
              · simp at hx
            have hright_eq : (∏ x ∈ S.filter (fun x => x.isRight), μ (Sum.elim (fun _ _ => (1 : ℝ)) A x ⁻¹' sets x)) =
                ∏ j ∈ S_r, μ (A j ⁻¹' sets (Sum.inr j)) := by
              refine Finset.prod_bij (fun x _ => match x with | Sum.inr j => j | Sum.inl _ => 0) ?_ ?_ ?_ ?_
              · rintro (i | j) hx
                · simp at hx
                · exact Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1
              · rintro (i₁ | j₁) hx₁ (i₂ | j₂) hx₂ h
                · simp at hx₁
                · simp at hx₁
                · simp at hx₂
                · exact congrArg Sum.inr h
              · intro j hj; exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hj, rfl⟩, rfl⟩
              · rintro (i | j) hx
                · simp at hx
                · rfl
            rw [hright_eq, hleft1, mul_one]
          rw [hprod_eq]
        · push Not at h1
          rcases h1 with ⟨i₀, hi₀S, hi₀_not⟩
          have hemp : (⋂ x ∈ S, Sum.elim (fun _ _ => (1 : ℝ)) A x ⁻¹' sets x) = ∅ := by
            ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro h; exact hi₀_not (h (Sum.inl i₀) hi₀S)
          have h0 : μ (Sum.elim (fun _ _ => (1 : ℝ)) A (Sum.inl i₀) ⁻¹' sets (Sum.inl i₀)) = 0 := by
            have : (fun _ : Ω => (1 : ℝ)) ⁻¹' sets (Sum.inl i₀) = ∅ := by ext; simp [hi₀_not]
            simp [this]
          rw [hemp, measure_empty, Finset.prod_eq_zero hi₀S h0]
      sameA := fun _ => rfl
      sameB := hQ.sameA
      nonnegativeA := fun _ => Filter.Eventually.of_forall fun _ => zero_le_one
      nonnegativeB := hQ.nonnegativeA
      integrableA := integrable_const (1 : ℝ)
      integrableB := hQ.integrableA
      meanA := by simp
      meanB := hQ.meanA }
  -- Choose Q_exp = α + 1, L' = (Q_exp + 1) / (ε / 2), δ' = min ((b - 1) / (2 * L')) 1
  set Q_exp : ℝ := α + 1
  set L' : ℝ := 2 * Q_exp / ε
  have hL'_pos : 0 < L' := by dsimp only [L', Q_exp]; positivity
  set δ' : ℝ := min ((b - 1) / (2 * L')) 1
  have hδ'_pos : 0 < δ' := lt_min (by positivity) one_pos
  have hLδ_lt : L' * δ' < b - 1 := by
    have h1 : δ' ≤ (b - 1) / (2 * L') := min_le_left _ _
    have h2 : L' * δ' ≤ (b - 1) / 2 := by
      calc L' * δ' ≤ L' * ((b - 1) / (2 * L')) := mul_le_mul_of_nonneg_left h1 hL'_pos.le
        _ = (b - 1) / 2 := by field_simp
    linarith
  set Ma : ℝ := ∫ ω, (A 0 ω) ^ b ∂μ
  have hMa_nn : 0 ≤ Ma := integral_nonneg_of_ae (hQ.nonnegativeA 0 |>.mono fun _ h => Real.rpow_nonneg h b)
  -- Two events: (1) some gap A_a > δ' * n (prob ≤ n * tail A (δ' n) = o(H(n))), (2) truncated sum > (1 + ε) * n (prob ≤ n^(-Q_exp) = o(H(n)))
  have htrunc_rem : Tendsto (fun n : ℕ =>
      (n : ℝ) * (L' * Real.log (n : ℝ) / (n : ℝ)) ^ b * Ma * Real.exp (L' * δ' * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    set γ_r : ℝ := (b - 1) - L' * δ'
    have hγ_r : 0 < γ_r := by dsimp only [γ_r]; linarith
    have hlog_lim : Tendsto (fun u : ℝ => (L' * Real.log u) ^ b * u ^ (-γ_r) * Ma) atTop (𝓝 0) := by
      set η : ℝ := γ_r / (2 * b)
      have hη : 0 < η := by positivity
      have hdom : Tendsto (fun u : ℝ => ((L' / η) ^ b * Ma) * u ^ (-(γ_r / 2))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < γ_r / 2)).const_mul ((L' / η) ^ b * Ma)
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hL'_pos.le (Real.log_nonneg hu)) b)
          (Real.rpow_nonneg (by linarith) _)) hMa_nn
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu0 : 0 < u := by linarith
        have hlog_le : Real.log u ≤ u ^ η / η := by
          have h1 : Real.log (u ^ η) ≤ u ^ η := by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 η)]
          rw [Real.log_rpow hu0] at h1; exact (le_div_iff₀' hη).mpr h1
        have hpow : (L' * Real.log u) ^ b ≤ (L' / η) ^ b * u ^ (γ_r / 2) := by
          have hb_ne : b ≠ 0 := by linarith
          have hηb : η * b = γ_r / 2 := by dsimp only [η]; field_simp [hb_ne]
          calc (L' * Real.log u) ^ b ≤ ((L' / η) * u ^ η) ^ b :=
                Real.rpow_le_rpow (mul_nonneg hL'_pos.le (Real.log_nonneg hu))
                  (by calc L' * Real.log u ≤ L' * (u ^ η / η) := mul_le_mul_of_nonneg_left hlog_le hL'_pos.le
                    _ = (L' / η) * u ^ η := by ring) (by linarith)
            _ = (L' / η) ^ b * (u ^ η) ^ b := Real.mul_rpow (by positivity) (Real.rpow_nonneg hu0.le _)
            _ = (L' / η) ^ b * u ^ (γ_r / 2) := by rw [← Real.rpow_mul hu0.le, hηb]
        have hcomb : u ^ (γ_r / 2) * u ^ (-γ_r) = u ^ (-(γ_r / 2)) := by
          rw [← Real.rpow_add hu0]; congr 1; ring
        calc (L' * Real.log u) ^ b * u ^ (-γ_r) * Ma
            ≤ ((L' / η) ^ b * u ^ (γ_r / 2)) * u ^ (-γ_r) * Ma :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hu0.le _)) hMa_nn
          _ = ((L' / η) ^ b * Ma) * (u ^ (γ_r / 2) * u ^ (-γ_r)) := by ring
          _ = ((L' / η) ^ b * Ma) * u ^ (-(γ_r / 2)) := by rw [hcomb]
    refine (hlog_lim.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp_eq : Real.exp (L' * δ' * Real.log (n : ℝ)) = (n : ℝ) ^ (L' * δ') := by
      rw [mul_comm, ← Real.rpow_def_of_pos hn_pos]
    have hdiv_pow : (L' * Real.log (n : ℝ) / (n : ℝ)) ^ b = (L' * Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-b) := by
      rw [Real.div_rpow (mul_nonneg hL'_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) hn_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    have hpow_n : (n : ℝ) * (n : ℝ) ^ (-b) * (n : ℝ) ^ (L' * δ') = (n : ℝ) ^ (-γ_r) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith : (1 : ℝ) + -b ≠ 0), ← Real.rpow_add hn_pos]
      congr 1; dsimp only [γ_r]; ring
    simp only [Function.comp_def]
    rw [hexp_eq, hdiv_pow]
    calc (L' * Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-γ_r) * Ma
        = (L' * Real.log (n : ℝ)) ^ b * ((n : ℝ) * (n : ℝ) ^ (-b) * (n : ℝ) ^ (L' * δ')) * Ma := by rw [hpow_n]
      _ = (n : ℝ) * ((L' * Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-b)) * Ma * (n : ℝ) ^ (L' * δ') := by ring
  -- Also n^(-Q_exp) = o(H(n)) since Q_exp = α + 1 > α - 1
  have hpow_oH : ∀ᶠ n : ℕ in atTop, Real.exp 1 * (n : ℝ) ^ (-Q_exp) ≤ H (tail μ (B 0)) (n : ℝ) := by
    obtain ⟨y₀, hy₀_pos, C₁, hC₁_pos, _, _, hpot⟩ :=
      regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨y₁, hy₁_ge, hy₁_Fpos⟩ := ((eventually_ge_atTop y₀).and (regularServiceTail_pos hF)).exists
    have hy₁_pos : 0 < y₁ := lt_of_lt_of_le hy₀_pos hy₁_ge
    have hlim0 : Tendsto (fun n : ℕ => (Real.exp 1 / (tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul _
    filter_upwards [hlim0.eventually (gt_mem_nhds one_pos),
      eventually_ge_atTop (⌈y₁⌉₊ + 1)] with n hn hny1
    have hn_y1 : y₁ ≤ (n : ℝ) := le_trans (Nat.le_ceil y₁) (by exact_mod_cast (by omega : ⌈y₁⌉₊ ≤ n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hy₁_pos hn_y1
    have hpot_n := (hpot y₁ hy₁_ge ((n : ℝ) / y₁) ((one_le_div hy₁_pos).mpr hn_y1)).1
    rw [div_mul_cancel₀ _ hy₁_pos.ne'] at hpot_n
    have hFn_lo : tail μ (B 0) y₁ * C₁ * ((n : ℝ) / y₁) ^ (-α - 1 / 2) ≤ tail μ (B 0) (n : ℝ) := by
      have := (le_div_iff₀ hy₁_Fpos).mp hpot_n; linarith
    have hHn_lo : (tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2)) * (n : ℝ) ^ (1 - α - 1 / 2) ≤ H (tail μ (B 0)) (n : ℝ) := by
      unfold H
      have hpow1 : ((n : ℝ) / y₁) ^ (-α - 1 / 2) = y₁ ^ (α + 1 / 2) * (n : ℝ) ^ (-α - 1 / 2) := by
        rw [Real.div_rpow hn_pos.le hy₁_pos.le, div_eq_mul_inv, ← Real.rpow_neg hy₁_pos.le,
          show -(-α - 1 / 2) = α + 1 / 2 by ring, mul_comm]
      have hpow2 : (n : ℝ) * (n : ℝ) ^ (-α - 1 / 2) = (n : ℝ) ^ (1 - α - 1 / 2) := by
        rw [← Real.rpow_one_add' hn_pos.le (by linarith : (1 : ℝ) + (-α - 1 / 2) ≠ 0)]; congr 1; ring
      calc _ = (tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2)) * ((n : ℝ) * (n : ℝ) ^ (-α - 1 / 2)) := by rw [hpow2]
        _ = (n : ℝ) * (tail μ (B 0) y₁ * C₁ * ((n : ℝ) / y₁) ^ (-α - 1 / 2)) := by rw [hpow1]; ring
        _ ≤ (n : ℝ) * tail μ (B 0) (n : ℝ) := mul_le_mul_of_nonneg_left hFn_lo hn_pos.le
    have hratio_le : Real.exp 1 * (n : ℝ) ^ (-Q_exp) ≤
        (tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2)) * (n : ℝ) ^ (1 - α - 1 / 2) := by
      have h1 : (n : ℝ) ^ (-Q_exp) = (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (1 - α - 1 / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [Q_exp]; ring
      rw [h1]
      have h2 := (div_lt_iff₀ (by positivity : 0 < tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2))).mp (by
        calc Real.exp 1 * (n : ℝ) ^ (-(3 / 2 : ℝ)) / (tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2))
            = (Real.exp 1 / (tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2))) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
          _ < 1 := hn)
      rw [one_mul] at h2
      calc Real.exp 1 * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (1 - α - 1 / 2))
          = (Real.exp 1 * (n : ℝ) ^ (-(3 / 2 : ℝ))) * (n : ℝ) ^ (1 - α - 1 / 2) := by ring
        _ ≤ (tail μ (B 0) y₁ * C₁ * y₁ ^ (α + 1 / 2)) * (n : ℝ) ^ (1 - α - 1 / 2) :=
            mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg hn_pos.le _)
    exact hratio_le.trans hHn_lo
  -- Also tail A (δ' n) ≤ 2 * δ'^(-α) * F(n) eventually
  have hAδ_ev : ∀ᶠ n : ℕ in atTop, tail μ (A 0) (δ' * (n : ℝ)) ≤ (2 * δ' ^ (-α)) * tail μ (B 0) (n : ℝ) := by
    have h1 := ((hlight.comp (tendsto_id.const_mul_atTop hδ'_pos)).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds one_pos)
    have h2 := ((regularServiceTail_ratio hF hδ'_pos).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by linarith [Real.rpow_pos_of_pos hδ'_pos (-α)] : δ' ^ (-α) < 2 * δ' ^ (-α)))
    filter_upwards [h1, h2, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF),
      ((tendsto_id.const_mul_atTop hδ'_pos).comp tendsto_natCast_atTop_atTop).eventually (regularServiceTail_pos hF)]
      with n hlt1 hlt2 hFn hFδn
    have hA_le_B : tail μ (A 0) (δ' * (n : ℝ)) ≤ tail μ (B 0) (δ' * (n : ℝ)) := by
      dsimp only [Function.comp_def, id_eq] at hlt1 hFδn
      simpa only [one_mul] using ((div_lt_iff₀ hFδn).mp hlt1).le
    have hB_le : tail μ (B 0) (δ' * (n : ℝ)) ≤ (2 * δ' ^ (-α)) * tail μ (B 0) (n : ℝ) := ((div_lt_iff₀ hFn).mp hlt2).le
    exact hA_le_B.trans hB_le
  refine ⟨2 * δ' ^ (-α) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, htrunc_rem.eventually (gt_mem_nhds one_pos),
    hpow_oH, hAδ_ev, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
    with n hn hrem hpo hAδ hFn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set θ : ℝ := L' * Real.log (n : ℝ) / (n : ℝ)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  set M_cut : ℝ := δ' * (n : ℝ)
  have hM_cut_pos : 0 < M_cut := by dsimp only [M_cut]; positivity
  let S_idx : Finset ℤ := Finset.Ico (-(n : ℤ)) 0
  have hS_card : S_idx.card = n := by dsimp only [S_idx]; rw [Int.card_Ico]; omega
  let E_big : Set Ω := ⋃ a ∈ S_idx, {ω | M_cut < A a ω}
  let E_tr : Set Ω := {ω | (1 + ε) * (n : ℝ) < ∑ a ∈ S_idx, Set.indicator {ω' | A a ω' ≤ M_cut} (A a) ω}
  have hsub : {ω | (1 + ε) * (n : ℝ) < ∑ a ∈ S_idx, A a ω} ⊆ E_big ∪ E_tr := by
    intro ω hω
    by_cases hbig : ω ∈ E_big
    · exact Or.inl hbig
    · right
      simp only [E_big, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hbig
      have hsum_eq : ∑ a ∈ S_idx, Set.indicator {ω' | A a ω' ≤ M_cut} (A a) ω = ∑ a ∈ S_idx, A a ω :=
        Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (show ω ∈ {ω' | A a ω' ≤ M_cut} from hbig a ha) _
      simpa only [E_tr, Set.mem_setOf_eq, hsum_eq] using hω
  have hE_big_le : μ E_big ≤ ENNReal.ofReal ((2 * δ' ^ (-α)) * H (tail μ (B 0)) (n : ℝ)) := by
    have h1 : μ E_big ≤ ∑ a ∈ S_idx, μ {ω | M_cut < A a ω} := measure_biUnion_finset_le _ _
    have h2 : ∀ a ∈ S_idx, μ {ω | M_cut < A a ω} = ENNReal.ofReal (tail μ (A 0) M_cut) := fun a _ => by
      have hsame := (hQ.identDistribA a).measure_mem_eq (s := Set.Ioi M_cut) measurableSet_Ioi
      change μ (A a ⁻¹' Set.Ioi M_cut) = _
      rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hS_card, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold H M_cut
    calc (n : ℝ) * tail μ (A 0) (δ' * (n : ℝ))
        ≤ (n : ℝ) * ((2 * δ' ^ (-α)) * tail μ (B 0) (n : ℝ)) := mul_le_mul_of_nonneg_left hAδ hn_pos.le
      _ = (2 * δ' ^ (-α)) * ((n : ℝ) * tail μ (B 0) (n : ℝ)) := by ring
  have hE_tr_le : μ E_tr ≤ ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) := by
    have hch := chernoff_interval_services hb1.le hb2 hθ_pos hM_cut_pos.le hQ_swap hAb_int S_idx
      (t := (1 + ε) * (n : ℝ)) (fun _ => M_cut) (fun _ _ => hM_cut_pos.le) (fun _ _ => le_rfl)
    refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hS_card]
    have hθM : θ * M_cut = L' * δ' * Real.log (n : ℝ) := by dsimp only [θ, M_cut]; field_simp
    have hθ_n : θ * (1 * (n : ℝ) - (1 + ε) * (n : ℝ)) = -(2 * Q_exp) * Real.log (n : ℝ) := by
      dsimp only [θ, L']; field_simp [hn_pos.ne', hε.ne']; ring
    have hexp_le : Real.exp (-(θ * ((1 + ε) * (n : ℝ))) +
        (n : ℝ) * (θ * 1 + θ ^ b * Ma * Real.exp (θ * M_cut))) ≤ Real.exp 1 * (n : ℝ) ^ (-Q_exp) := by
      have harg_eq : -(θ * ((1 + ε) * (n : ℝ))) + (n : ℝ) * (θ * 1 + θ ^ b * Ma * Real.exp (θ * M_cut)) =
          θ * (1 * (n : ℝ) - (1 + ε) * (n : ℝ)) + (n : ℝ) * θ ^ b * Ma * Real.exp (θ * M_cut) := by ring
      rw [harg_eq, hθ_n, hθM]
      have h1 : -(2 * Q_exp) * Real.log (n : ℝ) + (n : ℝ) * θ ^ b * Ma * Real.exp (L' * δ' * Real.log (n : ℝ)) ≤
          1 + (-Q_exp) * Real.log (n : ℝ) := by
        have hq_pos : 0 < Q_exp := by dsimp only [Q_exp]; linarith
        linarith [hrem, mul_pos hq_pos hlog_pos]
      calc Real.exp (-(2 * Q_exp) * Real.log (n : ℝ) + (n : ℝ) * θ ^ b * Ma * Real.exp (L' * δ' * Real.log (n : ℝ)))
          ≤ Real.exp (1 + (-Q_exp) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
        _ = Real.exp 1 * Real.exp ((-Q_exp) * Real.log (n : ℝ)) := Real.exp_add _ _
        _ = Real.exp 1 * (n : ℝ) ^ (-Q_exp) := by rw [mul_comm (-Q_exp), ← Real.rpow_def_of_pos hn_pos]
    have hrew_arg : -θ * ((1 + ε) * (n : ℝ)) + (n : ℝ) * (θ * 1 + θ ^ b * Real.exp (θ * M_cut) * ∫ ω, A 0 ω ^ b ∂μ) =
        -(θ * ((1 + ε) * (n : ℝ))) + (n : ℝ) * (θ * 1 + θ ^ b * Ma * Real.exp (θ * M_cut)) := by
      dsimp only [Ma]; ring
    rw [hrew_arg]
    exact hexp_le.trans hpo
  calc μ {ω | (1 + ε) * (n : ℝ) < ∑ a ∈ S_idx, A a ω}
      ≤ μ E_big + μ E_tr := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((2 * δ' ^ (-α)) * H (tail μ (B 0)) (n : ℝ)) +
        ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) := add_le_add hE_big_le hE_tr_le
    _ = ENNReal.ofReal ((2 * δ' ^ (-α) + 1) * H (tail μ (B 0)) (n : ℝ)) := by
        have hH_nn : 0 ≤ H (tail μ (B 0)) (n : ℝ) := mul_nonneg hn_pos.le hFn.le
        rw [← ENNReal.ofReal_add (by positivity) hH_nn]; ring_nf

end OrderedAgeWeights

end

end FossHalfLoad

#print axioms FossHalfLoad.orderedAgeWeight_asymp
#print axioms FossHalfLoad.orderedAgeWeight_gt_K_le
#print axioms FossHalfLoad.sum_H_pow_div_n_O_H_pow
#print axioms FossHalfLoad.gap_upper_dev_bound
