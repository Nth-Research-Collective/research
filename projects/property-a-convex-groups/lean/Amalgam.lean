import TreeA
import GroupGeo
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.PushoutI

/-!
# Amalgamated products

The tree of an amalgamated product of two groups over a common subgroup, from Mathlib's normal
forms, and Property A of the product.
-/

open Set Metric Monoid Monoid.PushoutI Monoid.PushoutI.NormalWord

universe u v w

namespace PropA

/-- Property A for all proper left-invariant metrics, from one of them. -/
lemma groupPropertyA_of_metric {G : Type u} [Group G] [Countable G] (m : MetricSpace G)
    (hm : IsProperLeftInvariant G m) (hA : PropertyA G) :
    GroupPropertyA G ∧ ExactGroup.{u, w} G := by
  have h1 : IsIsometricSMul G G := ⟨fun g => Isometry.of_dist_eq fun x y => hm.1 g x y⟩
  have h2 : MetricallyProper G G := fun x r => by
    refine Finite.of_finite_image ((hm.2 x r).subset ?_) (mul_left_injective x).injOn
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_closedBall, dist_comm]; exact hg
  have hnet : IsNet 0 (univ : Set G) := fun x => ⟨x, mem_closedBall_self le_rfl, mem_univ x⟩
  have hA' : PropertyA (univ : Set G) := by
    have : Nonempty (univ : Set G) := ⟨⟨1, mem_univ _⟩⟩
    exact hA.pullback (fun x : (univ : Set G) => (x : G)) (fun R => ⟨R, fun _ _ h => h⟩)
      (fun S => ⟨S, fun _ _ h => h⟩)
  exact group_conclusion h2 hnet hA'

/-- Property A passes to a group that embeds. -/
theorem GroupPropertyA.of_injective {G : Type u} {K : Type v} [Group G] [Group K]
    (hG : GroupPropertyA G) (f : K →* G) (hf : Function.Injective f) :
    GroupPropertyA K ∧ ExactGroup.{v, w} K := by
  obtain ⟨⟨m, hm⟩, hA⟩ := hG
  let _ := m
  have hA' := hA m hm
  let _ : MulAction K G := MulAction.compHom G f
  have hsm : ∀ (k : K) (g : G), k • g = f k * g := fun _ _ => rfl
  have h1 : IsIsometricSMul K G := ⟨fun k => Isometry.of_dist_eq fun x y => hm.1 (f k) x y⟩
  have h2 : MetricallyProper K G := fun x r => by
    refine Finite.of_finite_image (f := fun k => f k * x) ((hm.2 x r).subset ?_)
      ((mul_left_injective x).comp hf).injOn
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_closedBall, dist_comm]; exact hg
  have hnet : IsNet 0 (univ : Set G) := fun x => ⟨x, mem_closedBall_self le_rfl, mem_univ x⟩
  have hA'' : PropertyA (univ : Set G) := by
    have : Nonempty (univ : Set G) := ⟨⟨1, mem_univ _⟩⟩
    exact hA'.pullback (fun x : (univ : Set G) => (x : G)) (fun R => ⟨R, fun _ _ h => h⟩)
      (fun S => ⟨S, fun _ _ h => h⟩)
  have := h2.countable
  exact group_conclusion h2 hnet hA''

/-- The image of a group with Property A has Property A as a subset. -/
lemma aOn_range {G K : Type u} [Group G] [Group K] [m : MetricSpace G]
    (hm : IsProperLeftInvariant G m) (f : K →* G) (hf : Function.Injective f)
    (hK : GroupPropertyA K) : AOn (range f) := by
  let mK : MetricSpace K := MetricSpace.induced f hf m
  have hd : ∀ x y : K, dist x y = dist (f x) (f y) := fun _ _ => rfl
  have hA : PropertyA K := hK.2 mK ⟨fun g x y => by rw [hd, hd, map_mul, map_mul, hm.1],
    fun x r => Finite.of_finite_image ((hm.2 (f x) r).subset (by
      rintro _ ⟨y, hy, rfl⟩; exact hy)) hf.injOn⟩
  rw [← aOn_univ_iff] at hA
  intro R hR ε hε
  obtain ⟨S, η, h1, h2⟩ := hA R hR ε hε
  have key : ∀ k, Function.extend f (fun k => η k) 0 (f k) = η k := fun k => hf.extend_apply _ _ k
  refine ⟨S, fun x => Function.extend f (Function.extend f (fun k => η k) 0 x) 0, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    obtain ⟨a1, a2, a3⟩ := h1 k trivial
    simp only [key]
    refine ⟨fun z => ?_, (hasSum_extend_zero hf).2 a2, fun z hz => ?_⟩
    · by_cases h : ∃ k', f k' = z
      · obtain ⟨k', rfl⟩ := h; rw [hf.extend_apply]; exact a1 k'
      · rw [Function.extend_apply' _ _ _ h]; rfl
    · by_cases h : ∃ k', f k' = z
      · obtain ⟨k', rfl⟩ := h
        rw [Function.mem_support, hf.extend_apply] at hz
        exact a3 hz
      · exact (hz (by rw [Function.extend_apply' _ _ _ h]; rfl)).elim
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hkl
    simp only [key]
    refine le_trans (le_of_eq ?_) (h2 k trivial l trivial hkl)
    have e : ∀ z, ‖(Function.extend f (η k) 0 - Function.extend f (η l) 0) z‖ₑ =
        Function.extend f (fun k' => ‖(η k - η l) k'‖ₑ) 0 z := fun z => by
      by_cases h : ∃ k', f k' = z
      · obtain ⟨k', rfl⟩ := h
        rw [Pi.sub_apply, hf.extend_apply, hf.extend_apply, hf.extend_apply]; rfl
      · rw [Pi.sub_apply, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h,
          Function.extend_apply' _ _ _ h]; simp
    rw [nrm, nrm, tsum_congr e, tsum_extend_zero hf]

section Tree

variable {G : Bool → Type u} {H : Type u} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- The coset `g G_i` as a vertex. -/
def vx (φ : ∀ i, H →* G i) (i : Bool) (g : PushoutI φ) :
    Σ i : Bool, PushoutI φ ⧸ (of (φ := φ) i).range := ⟨i, (g : PushoutI φ ⧸ (of (φ := φ) i).range)⟩

lemma vx_eq {i : Bool} {g g' : PushoutI φ} (h : ∃ k, g' = g * of i k) : vx φ i g = vx φ i g' := by
  obtain ⟨k, rfl⟩ := h
  refine congrArg (Sigma.mk i) (QuotientGroup.eq.2 ⟨k, ?_⟩)
  group

/-- The tree of an amalgamated product: `g G_1` and `g G_2` are joined. -/
def amTree (φ : ∀ i, H →* G i) : SimpleGraph (Σ i : Bool, PushoutI φ ⧸ (of (φ := φ) i).range) where
  Adj a b := ∃ i g, a = vx φ i g ∧ b = vx φ (!i) g
  symm := by
    constructor
    rintro _ _ ⟨i, g, rfl, rfl⟩
    exact ⟨!i, g, rfl, by rw [Bool.not_not]⟩
  loopless := by
    constructor
    rintro a ⟨i, g, h1, h2⟩
    have := congrArg Sigma.fst (h1.symm.trans h2)
    simp [vx] at this

lemma smul_vx (x : PushoutI φ) (i : Bool) (g : PushoutI φ) : x • vx φ i g = vx φ i (x * g) := rfl

lemma amTree_smul (x : PushoutI φ) (a b) (h : (amTree φ).Adj a b) :
    (amTree φ).Adj (x • a) (x • b) := by
  obtain ⟨i, g, rfl, rfl⟩ := h
  exact ⟨i, x * g, rfl, rfl⟩

lemma amTree_reachable (a : Σ i : Bool, PushoutI φ ⧸ (of (φ := φ) i).range) :
    (amTree φ).Reachable (vx φ true 1) a := by
  have hadj : ∀ i g, (amTree φ).Adj (vx φ i g) (vx φ (!i) g) := fun i g => ⟨i, g, rfl, rfl⟩
  have key : ∀ g : PushoutI φ, (amTree φ).Reachable (vx φ true 1) (vx φ true g) := by
    intro g
    have hof : ∀ i (k : G i), (amTree φ).Reachable (vx φ true 1) (vx φ true (of i k)) := by
      intro i k
      cases i
      · have e : vx φ false 1 = vx φ false (of false k) := vx_eq ⟨k, by simp⟩
        exact (hadj true 1).reachable.trans (by
          rw [show (!true) = false from rfl, e]; exact (hadj false _).reachable)
      · have e : vx φ true 1 = vx φ true (of true k) := vx_eq ⟨k, by simp⟩
        rw [← e]
    induction g using PushoutI.induction_on with
    | of i k => exact hof i k
    | base h => rw [← of_apply_eq_base φ true]; exact hof true _
    | mul x y hx hy =>
      refine hx.trans ?_
      obtain ⟨w⟩ := hy
      let f : amTree φ →g amTree φ := ⟨(x • ·), fun h => amTree_smul x _ _ h⟩
      have := (w.map f).reachable
      have e : f (vx φ true 1) = vx φ true x := by
        show vx φ true (x * 1) = _; rw [mul_one]
      rwa [e] at this
  obtain ⟨i, q⟩ := a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  cases i
  · exact (key g).trans (hadj true g).reachable
  · exact key g

variable [∀ i, DecidableEq (G i)] (d : Transversal φ)

/-- The part of the normal form of `x` after the letters in `G i`. -/
noncomputable def rest (i : Bool) (x : PushoutI φ) : PushoutI φ :=
  ofCoprodI (equivPair i (x • (empty : NormalWord d))).tail.prod

lemma rest_mul (i : Bool) (k : G i) (x : PushoutI φ) : rest d i (of i k * x) = rest d i x := by
  rw [rest, mul_smul, summand_smul_def, Equiv.apply_symm_apply]; rfl

lemma equivPair_toPair (i : Bool) (w : NormalWord d) : (equivPair i w).toPair =
    CoprodI.Word.equivPair i (CoprodI.of (φ i w.head) • w.toWord) := rfl

lemma eq_mul_rest (i : Bool) (x : PushoutI φ) : ∃ k, x = of i k * rest d i x := by
  set w : NormalWord d := x • empty with hw
  have h1 : w.prod = x := by rw [hw, NormalWord.prod_smul, NormalWord.prod_empty, mul_one]
  refine ⟨(equivPair i w).head, ?_⟩
  have h2 := CoprodI.Word.equivPair_head_smul_equivPair_tail (i := i)
    (CoprodI.of (φ i w.head) • w.toWord)
  rw [← equivPair_toPair] at h2
  have h3 := congrArg (fun v => ofCoprodI (φ := φ) (CoprodI.Word.prod v)) h2
  simp only [CoprodI.Word.prod_smul, map_mul, ofCoprodI_of] at h3
  rw [rest, ← hw, h3, of_apply_eq_base, ← h1]
  rfl

lemma rest_eq (i : Bool) (x : PushoutI φ)
    (h : (x • (empty : NormalWord d)).fstIdx ≠ some i) : ∃ k : H, rest d i x = base φ k * x := by
  set w : NormalWord d := x • empty with hw
  have h1 : w.prod = x := by rw [hw, NormalWord.prod_smul, NormalWord.prod_empty, mul_one]
  refine ⟨w.head⁻¹, ?_⟩
  have h2 : (equivPair i w).tail = w.toWord := by
    show (equivPair i w).toPair.tail = _
    rw [equivPair_toPair, CoprodI.Word.equivPair_smul_same,
      CoprodI.Word.equivPair_eq_of_fstIdx_ne h]
  rw [rest, ← hw, h2]
  conv_rhs => rw [← h1]
  rw [NormalWord.prod, map_inv, inv_mul_cancel_left]

lemma rest_one (i : Bool) : rest d i 1 = 1 := by
  rw [rest, one_smul]
  have : (equivPair i (empty : NormalWord d)).toPair.tail = CoprodI.Word.empty := by
    rw [equivPair_toPair, CoprodI.Word.equivPair_smul_same,
      CoprodI.Word.equivPair_eq_of_fstIdx_ne (by simp [CoprodI.Word.fstIdx])]
    rfl
  rw [this]; simp

/-- The parent function with the root at an edge. -/
noncomputable def amPar (a : Σ i : Bool, PushoutI φ ⧸ (of (φ := φ) i).range) :
    Σ i : Bool, PushoutI φ ⧸ (of (φ := φ) i).range :=
  Quotient.liftOn' a.2 (fun g => vx φ (!a.1) (rest d a.1 g⁻¹)⁻¹) (by
    intro g g' h
    obtain ⟨k, hk⟩ := QuotientGroup.leftRel_apply.1 h
    have : g⁻¹ = of a.1 k * g'⁻¹ := by rw [hk]; group
    show vx φ _ (rest d a.1 g⁻¹)⁻¹ = vx φ _ (rest d a.1 g'⁻¹)⁻¹
    rw [this, rest_mul])

lemma amPar_vx (i : Bool) (g : PushoutI φ) : amPar d (vx φ i g) = vx φ (!i) (rest d i g⁻¹)⁻¹ := rfl

lemma amPar_step (a) : (amTree φ).Adj a (amPar d a) := by
  obtain ⟨i, q⟩ := a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨i, (rest d i g⁻¹)⁻¹, ?_, rfl⟩
  obtain ⟨k, hk⟩ := eq_mul_rest d i g⁻¹
  refine vx_eq ⟨k, ?_⟩
  have := congrArg (·⁻¹) hk
  simp only [inv_inv, mul_inv_rev] at this
  nth_rewrite 2 [this]
  group

lemma amPar_edge (a b) (h : (amTree φ).Adj a b) : amPar d a = b ∨ amPar d b = a := by
  have key : ∀ i (g : PushoutI φ), (g⁻¹ • (empty : NormalWord d)).fstIdx ≠ some i →
      amPar d (vx φ i g) = vx φ (!i) g := fun i g h => by
    obtain ⟨k, hk⟩ := rest_eq d i g⁻¹ h
    rw [amPar_vx, hk]
    refine (vx_eq ⟨φ (!i) k⁻¹, ?_⟩).symm
    rw [of_apply_eq_base, map_inv, mul_inv_rev, inv_inv]
  obtain ⟨i, g, rfl, rfl⟩ := h
  by_cases h1 : (g⁻¹ • (empty : NormalWord d)).fstIdx = some i
  · right
    rw [key (!i) g (by rw [h1]; simp), Bool.not_not]
  · exact Or.inl (key i g h1)

open scoped Classical in
include d in
/-- The parent function with root `g G_i`. -/
theorem parentFn (r : Σ i : Bool, PushoutI φ ⧸ (of (φ := φ) i).range) :
    Nonempty (ParentFn (amTree φ) r) := by
  obtain ⟨i, q⟩ := r
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  -- first for the coset of `1`
  let p₀ : (Σ i : Bool, PushoutI φ ⧸ (of (φ := φ) i).range) → _ := fun a =>
    if a = vx φ i 1 then a else amPar d a
  have hroot : ∀ j, amPar d (vx φ j 1) = vx φ (!j) 1 := fun j => by
    rw [amPar_vx, inv_one, rest_one, inv_one]
  have h1 : p₀ (vx φ i 1) = vx φ i 1 := ite_eq_left rfl
  have h2 : ∀ a, a ≠ vx φ i 1 → p₀ a = amPar d a := fun a ha => ite_eq_right ha
  have h3 : ∀ a b, (amTree φ).Adj a b → p₀ a = b ∨ p₀ b = a := by
    have aux : ∀ b, (amTree φ).Adj (vx φ i 1) b → p₀ b = vx φ i 1 := by
      intro b hb
      rw [h2 b hb.ne']
      rcases amPar_edge d _ _ hb with h | h
      · rw [← h, hroot, hroot, Bool.not_not]
      · exact h
    intro a b hab
    by_cases ha : a = vx φ i 1
    · subst ha; exact Or.inr (aux b hab)
    by_cases hb : b = vx φ i 1
    · subst hb; exact Or.inl (aux a hab.symm)
    rw [h2 a ha, h2 b hb]
    exact amPar_edge d a b hab
  have hr : g • vx φ i 1 = vx φ i g := by rw [smul_vx, mul_one]
  exact ⟨{
    p := fun a => g • p₀ (g⁻¹ • a)
    root := by
      show g • p₀ (g⁻¹ • vx φ i g) = vx φ i g
      rw [← hr, inv_smul_smul, h1]
    step := fun a ha => by
      have h4 : g⁻¹ • a ≠ vx φ i 1 := fun h => ha (by
        rw [inv_smul_eq_iff, hr] at h; exact h)
      have := amTree_smul g _ _ (amPar_step d (g⁻¹ • a))
      rwa [smul_inv_smul, ← h2 _ h4] at this
    edge := fun a b hab => by
      rcases h3 _ _ (amTree_smul g⁻¹ _ _ hab) with h | h
      · left; show g • p₀ (g⁻¹ • a) = b; rw [h, smul_inv_smul]
      · right; show g • p₀ (g⁻¹ • b) = a; rw [h, smul_inv_smul] }⟩

end Tree

/-- An amalgamated product of two groups with Property A has Property A and is exact. -/
theorem amalgam_propertyA {G : Bool → Type u} {H : Type u} [∀ i, Group (G i)] [Group H]
    {φ : ∀ i, H →* G i} (hφ : ∀ i, Function.Injective (φ i)) [Countable (PushoutI φ)]
    (hG : ∀ i, GroupPropertyA (G i)) :
    GroupPropertyA (PushoutI φ) ∧ ExactGroup.{u, w} (PushoutI φ) := by
  classical
  obtain ⟨d⟩ := transversal_nonempty φ hφ
  obtain ⟨m, hm⟩ := exists_properLeftInvariant (G := PushoutI φ)
  let _ := m
  refine groupPropertyA_of_metric m hm ?_
  refine propertyA_of_tree (T := amTree φ) (F := {vx φ true 1, vx φ false 1}) hm
    (fun g a b => amTree_smul g a b) (fun a b => ?_) (parentFn d) ?_ ⟨_, Finset.mem_insert_self _ _⟩
    ?_
  · obtain ⟨w⟩ := (amTree_reachable a).symm.trans (amTree_reachable b)
    exact ⟨_, w, le_rfl⟩
  · rintro ⟨i, q⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨vx φ i 1, by cases i <;> simp, g, ?_⟩
    rw [smul_vx, mul_one]; rfl
  · have key : ∀ i, AOn {x : PushoutI φ | x • vx φ i 1 = vx φ i 1} := fun i => by
      refine (aOn_range hm (of i) (of_injective hφ i) (hG i)).mono fun x hx => ?_
      have hx' : vx φ i (x * 1) = vx φ i 1 := hx
      have h1 : ((x * 1 : PushoutI φ) : PushoutI φ ⧸ (of (φ := φ) i).range) = (1 : PushoutI φ) :=
        eq_of_heq (Sigma.mk.inj hx').2
      obtain ⟨k, hk⟩ := QuotientGroup.eq.1 h1
      exact ⟨k⁻¹, by rw [map_inv, hk]; group⟩
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact key true
    · rw [Finset.mem_singleton.1 hw]; exact key false

end PropA
