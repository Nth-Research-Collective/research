import LeanProject.PottsC4Statement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Machine-checked proof of `Challenge.frozen` for the four-cycle nine-color
counterexample (`C_4`, `q = 9`, `v = 1`, ratio `12788 / 12769 > 1`).

No `sorry`, no `native_decide`, no custom axioms, and no new notation or
global instances.
-/

open scoped BigOperators

namespace PottsC4Proof

open PottsC4

private abbrev Mask := Bool × Bool × Bool × Bool

private def bitOf (m : Mask) (e : E) : Bool :=
  match e with
  | ⟨0, _⟩ => m.1
  | ⟨1, _⟩ => m.2.1
  | ⟨2, _⟩ => m.2.2.1
  | ⟨3, _⟩ => m.2.2.2

private def setToMask (A : Finset E) : Mask :=
  (decide ((0 : E) ∈ A), decide ((1 : E) ∈ A), decide ((2 : E) ∈ A), decide ((3 : E) ∈ A))

private def maskToSet (m : Mask) : Finset E :=
  (Finset.univ : Finset E).filter fun e => bitOf m e = true

private lemma bitOf_setToMask (A : Finset E) (e : E) :
    bitOf (setToMask A) e = decide (e ∈ A) := by
  match e with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

private def maskEquiv : Finset E ≃ Mask where
  toFun := setToMask
  invFun := maskToSet
  left_inv := by
    intro A
    ext e
    simp [maskToSet, bitOf_setToMask]
  right_inv := by
    rintro ⟨b0, b1, b2, b3⟩
    ext <;> simp [setToMask, maskToSet, bitOf]

private def adjBool (m : Mask) (u v : V) : Bool :=
  ([0, 1, 2, 3] : List E).any fun e =>
    bitOf m e && (decide (edgeEnds e = (u, v)) || decide (edgeEnds e = (v, u)))

private def stepRel (m : Mask) (r : V → V → Bool) (u v : V) : Bool :=
  r u v || ([0, 1, 2, 3] : List V).any fun w => r u w && adjBool m w v

private def reachBoolMask (m : Mask) : V → V → Bool :=
  let r0 : V → V → Bool := fun u v => decide (u = v)
  let r1 := stepRel m r0
  let r2 := stepRel m r1
  stepRel m r2

private def reachBool (A : Finset E) (u v : V) : Bool :=
  reachBoolMask (setToMask A) u v

private lemma mem_list_fin4 : ∀ x : Fin 4, x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  decide

private lemma adjBool_iff (A : Finset E) (u v : V) :
    adjBool (setToMask A) u v = true ↔ (openGraph A).Adj u v := by
  unfold adjBool openGraph
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bitOf_setToMask]
  constructor
  · rintro ⟨e, _, he, h⟩
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, mem_list_fin4 e, he, h⟩

private lemma reachBoolMask_refl : ∀ (m : Mask) (u : V), reachBoolMask m u u = true := by
  decide

private lemma reachBoolMask_step_left :
    ∀ (m : Mask) (u v w : V),
      adjBool m u v = true → reachBoolMask m v w = true → reachBoolMask m u w = true := by
  decide

private lemma stepRel_to_reachable (A : Finset E) (r : V → V → Bool)
    (hr : ∀ u v, r u v = true → (openGraph A).Reachable u v) (u v : V)
    (h : stepRel (setToMask A) r u v = true) : (openGraph A).Reachable u v := by
  unfold stepRel at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hr u v h
  · rw [List.any_eq_true] at h
    rcases h with ⟨w, _, hbw⟩
    rw [Bool.and_eq_true] at hbw
    exact (hr u w hbw.1).trans ((adjBool_iff A w v).mp hbw.2).reachable

private lemma reachBool_iff (A : Finset E) (u v : V) :
    reachBool A u v = true ↔ (openGraph A).Reachable u v := by
  constructor
  · intro h
    have h0 : ∀ a b, decide (a = b) = true → (openGraph A).Reachable a b := by
      intro a b hab
      rw [decide_eq_true_eq] at hab
      subst hab
      exact SimpleGraph.Reachable.refl a
    have h1 := stepRel_to_reachable A _ h0
    have h2 := stepRel_to_reachable A _ h1
    exact stepRel_to_reachable A _ h2 u v h
  · rintro ⟨p⟩
    induction p with
    | nil => exact reachBoolMask_refl (setToMask A) _
    | @cons a b c hab _ ih =>
      exact reachBoolMask_step_left (setToMask A) a b c ((adjBool_iff A a b).mpr hab) ih

private def repMask (m : Mask) (u : V) : V :=
  if reachBoolMask m u 0 then 0
  else if reachBoolMask m u 1 then 1
  else if reachBoolMask m u 2 then 2
  else 3

private def rep (A : Finset E) (u : V) : V := repMask (setToMask A) u

private lemma repMask_reach : ∀ (m : Mask) (u : V), reachBoolMask m u (repMask m u) = true := by
  decide

private lemma repMask_eq_of_reach :
    ∀ (m : Mask) (u v : V), reachBoolMask m u v = true → repMask m u = repMask m v := by
  decide

private lemma repMask_idem : ∀ (m : Mask) (u : V), repMask m (repMask m u) = repMask m u := by
  decide

private def compRepsMask (m : Mask) : Finset V :=
  (Finset.univ : Finset V).image (repMask m)

private lemma numComponents_eq (A : Finset E) :
    numComponents A = (compRepsMask (setToMask A)).card := by
  unfold numComponents
  let e : (openGraph A).ConnectedComponent ≃ {v : V // v ∈ compRepsMask (setToMask A)} :=
    { toFun := SimpleGraph.ConnectedComponent.lift
        (fun u => ⟨rep A u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
        (by
          intro u v p _
          apply Subtype.ext
          exact repMask_eq_of_reach (setToMask A) u v ((reachBool_iff A u v).mpr ⟨p⟩))
      invFun := fun v => (openGraph A).connectedComponentMk v.1
      left_inv := by
        intro c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ u =>
          change (openGraph A).connectedComponentMk (rep A u) =
            (openGraph A).connectedComponentMk u
          apply SimpleGraph.ConnectedComponent.eq.mpr
          exact ((reachBool_iff A u (rep A u)).mp (repMask_reach (setToMask A) u)).symm
      right_inv := by
        rintro ⟨v, hv⟩
        rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
        apply Subtype.ext
        exact repMask_idem (setToMask A) u }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private def maskEdgeCount (m : Mask) : ℕ :=
  (if m.1 then 1 else 0) + (if m.2.1 then 1 else 0) +
  (if m.2.2.1 then 1 else 0) + (if m.2.2.2 then 1 else 0)

private def fkWeightMask (q v : ℚ) (m : Mask) : ℚ :=
  q ^ (compRepsMask m).card * v ^ maskEdgeCount m

private lemma maskEdgeCount_eq (A : Finset E) :
    maskEdgeCount (setToMask A) = A.card := by
  have h1 : A.card = ∑ e : E, if e ∈ A then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp
  have huniv : (Finset.univ : Finset E) = {0, 1, 2, 3} := by decide
  rw [h1, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [maskEdgeCount, setToMask, decide_eq_true_eq]
  omega

private lemma fkWeight_eq (q v : ℚ) (A : Finset E) :
    fkWeight q v A = fkWeightMask q v (setToMask A) := by
  unfold fkWeight fkWeightMask
  rw [numComponents_eq A, maskEdgeCount_eq A]

private lemma Z_fk_eq_sum_mask (q v : ℚ) :
    Z_fk q v = ∑ m : Mask, fkWeightMask q v m := by
  unfold Z_fk
  rw [← Equiv.sum_comp maskEquiv]
  refine Finset.sum_congr rfl fun A _ => ?_
  exact fkWeight_eq q v A

private lemma connWeight_eq_sum_mask (q v : ℚ) (u w : V) :
    connWeight q v u w =
      ∑ m : Mask, if reachBoolMask m u w then fkWeightMask q v m else 0 := by
  open Classical in
  unfold connWeight
  rw [← Equiv.sum_comp maskEquiv]
  refine Finset.sum_congr rfl fun A _ => ?_
  change (if (openGraph A).Reachable u w then fkWeight q v A else 0) =
    if reachBool A u w = true then fkWeightMask q v (setToMask A) else 0
  rw [← reachBool_iff A u w, fkWeight_eq q v A]
  by_cases h : reachBool A u w = true <;> simp [h]

private lemma C4_neighbor_zero :
    ∀ u : V, (∃ e : E, edgeEnds e = (0, u) ∨ edgeEnds e = (u, 0)) → u ∈ W := by
  decide

private lemma C4_separates : Separates C4 0 2 W := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro p
  cases p with
  | @cons _ u _ h q =>
    exact ⟨u, C4_neighbor_zero u h, by simp [SimpleGraph.Walk.start_mem_support]⟩

private lemma C4_reachable : C4.Reachable 0 2 := by
  have h01 : C4.Adj 0 1 := ⟨0, Or.inl rfl⟩
  have h12 : C4.Adj 1 2 := ⟨1, Or.inl rfl⟩
  exact h01.reachable.trans h12.reachable

private lemma sum_mask_expand {α : Type*} [AddCommMonoid α] (f : Mask → α) :
    (∑ m : Mask, f m) =
      f (false, false, false, false) + f (false, false, false, true) +
      f (false, false, true, false) + f (false, false, true, true) +
      f (false, true, false, false) + f (false, true, false, true) +
      f (false, true, true, false) + f (false, true, true, true) +
      f (true, false, false, false) + f (true, false, false, true) +
      f (true, false, true, false) + f (true, false, true, true) +
      f (true, true, false, false) + f (true, true, false, true) +
      f (true, true, true, false) + f (true, true, true, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private lemma compCount_val (m : Mask) :
    (compRepsMask m).card =
      (if repMask m 0 = 0 then 1 else 0) +
      (if repMask m 1 = 1 then 1 else 0) +
      (if repMask m 2 = 2 then 1 else 0) +
      (if repMask m 3 = 3 then 1 else 0) := by
  have h : ∀ m : Mask,
      (compRepsMask m).card =
        (if repMask m 0 = 0 then 1 else 0) +
        (if repMask m 1 = 1 then 1 else 0) +
        (if repMask m 2 = 2 then 1 else 0) +
        (if repMask m 3 = 3 then 1 else 0) := by
    decide
  exact h m

private def fkWeightNat (m : Mask) : ℕ :=
  9 ^ ((if repMask m 0 = 0 then 1 else 0) +
       (if repMask m 1 = 1 then 1 else 0) +
       (if repMask m 2 = 2 then 1 else 0) +
       (if repMask m 3 = 3 then 1 else 0))

private lemma fkWeightMask_9_1 (m : Mask) :
    fkWeightMask 9 1 m = (fkWeightNat m : ℚ) := by
  unfold fkWeightMask fkWeightNat
  rw [compCount_val m, one_pow, mul_one]
  push_cast
  rfl

private lemma Z_fk_val : Z_fk 9 1 = 10008 := by
  rw [Z_fk_eq_sum_mask]
  simp_rw [fkWeightMask_9_1]
  rw [← Nat.cast_sum]
  exact_mod_cast (by rw [sum_mask_expand]; decide : (∑ m : Mask, fkWeightNat m) = 10008)

private lemma connWeight_nat_cast (u w : V) :
    connWeight 9 1 u w =
      ((∑ m : Mask, if reachBoolMask m u w = true then fkWeightNat m else 0 : ℕ) : ℚ) := by
  rw [connWeight_eq_sum_mask]
  simp_rw [fkWeightMask_9_1]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : reachBoolMask m u w = true <;> simp [h]

private lemma connWeight_02_val : connWeight 9 1 0 2 = 207 := by
  rw [connWeight_nat_cast]
  exact_mod_cast (by rw [sum_mask_expand]; decide :
    (∑ m : Mask, if reachBoolMask m 0 2 = true then fkWeightNat m else 0) = 207)

private lemma connWeight_01_val : connWeight 9 1 0 1 = 1017 := by
  rw [connWeight_nat_cast]
  exact_mod_cast (by rw [sum_mask_expand]; decide :
    (∑ m : Mask, if reachBoolMask m 0 1 = true then fkWeightNat m else 0) = 1017)

private lemma connWeight_12_val : connWeight 9 1 1 2 = 1017 := by
  rw [connWeight_nat_cast]
  exact_mod_cast (by rw [sum_mask_expand]; decide :
    (∑ m : Mask, if reachBoolMask m 1 2 = true then fkWeightNat m else 0) = 1017)

private lemma connWeight_03_val : connWeight 9 1 0 3 = 1017 := by
  rw [connWeight_nat_cast]
  exact_mod_cast (by rw [sum_mask_expand]; decide :
    (∑ m : Mask, if reachBoolMask m 0 3 = true then fkWeightNat m else 0) = 1017)

private lemma connWeight_32_val : connWeight 9 1 3 2 = 1017 := by
  rw [connWeight_nat_cast]
  exact_mod_cast (by rw [sum_mask_expand]; decide :
    (∑ m : Mask, if reachBoolMask m 3 2 = true then fkWeightNat m else 0) = 1017)

private lemma tauFK_02_val : tauFK 9 1 0 2 = 23 / 1112 := by
  unfold tauFK
  rw [connWeight_02_val, Z_fk_val]
  norm_num

private lemma tauFK_W_vals :
    ∀ w ∈ W, tauFK 9 1 0 w = 113 / 1112 ∧ tauFK 9 1 w 2 = 113 / 1112 := by
  intro w hw
  have hcases : w = 1 ∨ w = 3 := by simpa [W] using hw
  rcases hcases with rfl | rfl
  · constructor
    · unfold tauFK; rw [connWeight_01_val, Z_fk_val]; norm_num
    · unfold tauFK; rw [connWeight_12_val, Z_fk_val]; norm_num
  · constructor
    · unfold tauFK; rw [connWeight_03_val, Z_fk_val]; norm_num
    · unfold tauFK; rw [connWeight_32_val, Z_fk_val]; norm_num

/-! ### Fortuin-Kasteleyn expansion for the `q`-state Potts spin model on `C_4` -/

private abbrev IsConstOn (A : Finset E) (q : ℕ) (σ : V → Fin q) : Prop :=
  ∀ e ∈ A, σ (edgeEnds e).1 = σ (edgeEnds e).2

private lemma isConstOn_iff_reachable (A : Finset E) (q : ℕ) (σ : V → Fin q) :
    IsConstOn A q σ ↔ ∀ u v, (openGraph A).Reachable u v → σ u = σ v := by
  constructor
  · intro h u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rcases hab with ⟨e, he, hEq | hEq⟩
      · have heq := h e he
        rw [hEq] at heq
        exact heq.trans ih
      · have heq := h e he
        rw [hEq] at heq
        exact heq.symm.trans ih
  · intro h e he
    apply h
    exact SimpleGraph.Adj.reachable ⟨e, he, Or.inl rfl⟩

private lemma pottsWeight_expand (q : ℕ) (v : ℚ) (σ : V → Fin q) :
    pottsWeight q v σ =
      ∑ A : Finset E, if IsConstOn A q σ then v ^ A.card else 0 := by
  unfold pottsWeight
  rw [Finset.prod_add]
  have h1 : ∀ A ∈ (Finset.univ : Finset E).powerset,
      (∏ _ ∈ A, (1 : ℚ)) * (∏ e ∈ (Finset.univ : Finset E) \ A,
        if σ (edgeEnds e).1 = σ (edgeEnds e).2 then v else 0) =
      if IsConstOn ((Finset.univ : Finset E) \ A) q σ then
        v ^ ((Finset.univ : Finset E) \ A).card else 0 := by
    intro A _
    simp only [Finset.prod_const_one, one_mul]
    by_cases h : IsConstOn ((Finset.univ : Finset E) \ A) q σ
    · rw [if_pos h]
      calc
        ∏ e ∈ (Finset.univ : Finset E) \ A,
            (if σ (edgeEnds e).1 = σ (edgeEnds e).2 then v else 0)
            = ∏ _ ∈ (Finset.univ : Finset E) \ A, v := by
              refine Finset.prod_congr rfl fun e he => ?_
              rw [if_pos (h e he)]
        _ = v ^ ((Finset.univ : Finset E) \ A).card := Finset.prod_const v
    · rw [if_neg h]
      unfold IsConstOn at h
      push Not at h
      rcases h with ⟨e, he, hne⟩
      exact Finset.prod_eq_zero he (if_neg hne)
  rw [Finset.sum_congr rfl h1]
  let complEquiv : Finset E ≃ Finset E :=
    { toFun := fun A => Finset.univ \ A
      invFun := fun A => Finset.univ \ A
      left_inv := fun A => by ext e; simp
      right_inv := fun A => by ext e; simp }
  rw [Finset.powerset_univ]
  exact Equiv.sum_comp complEquiv fun A => if IsConstOn A q σ then v ^ A.card else 0

private lemma card_constOn (A : Finset E) (q : ℕ) :
    ((Finset.univ : Finset (V → Fin q)).filter fun σ => IsConstOn A q σ).card =
      q ^ numComponents A := by
  let e : {σ : V → Fin q // IsConstOn A q σ} ≃ ((openGraph A).ConnectedComponent → Fin q) :=
    { toFun := fun σ => SimpleGraph.ConnectedComponent.lift σ.1 (by
        intro u v p _
        exact (isConstOn_iff_reachable A q σ.1).mp σ.2 u v ⟨p⟩)
      invFun := fun f =>
        ⟨fun u => f ((openGraph A).connectedComponentMk u), by
          rw [isConstOn_iff_reachable]
          intro u v huv
          congr 1
          exact SimpleGraph.ConnectedComponent.eq.mpr huv⟩
      left_inv := by
        intro σ
        apply Subtype.ext
        funext u
        rfl
      right_inv := by
        intro f
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ u => rfl }
  have hcard : ((Finset.univ : Finset (V → Fin q)).filter fun σ => IsConstOn A q σ).card =
      Nat.card {σ : V → Fin q // IsConstOn A q σ} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  rw [hcard, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

private lemma card_constOn_same (A : Finset E) (q : ℕ) (u w : V) :
    open Classical in
    q * ((Finset.univ : Finset (V → Fin q)).filter
        fun σ => σ u = σ w ∧ IsConstOn A q σ).card =
      if (openGraph A).Reachable u w then q * q ^ numComponents A else q ^ numComponents A := by
  open Classical in
  by_cases hreach : (openGraph A).Reachable u w
  · rw [if_pos hreach]
    congr 1
    have hfilt :
        ((Finset.univ : Finset (V → Fin q)).filter fun σ => σ u = σ w ∧ IsConstOn A q σ) =
        ((Finset.univ : Finset (V → Fin q)).filter fun σ => IsConstOn A q σ) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hconst
        exact ⟨(isConstOn_iff_reachable A q σ).mp hconst u w hreach, hconst⟩
    rw [hfilt, card_constOn]
  · rw [if_neg hreach]
    let cu : (openGraph A).ConnectedComponent := (openGraph A).connectedComponentMk u
    let cw : (openGraph A).ConnectedComponent := (openGraph A).connectedComponentMk w
    have hne : cu ≠ cw := by
      intro heq
      exact hreach (SimpleGraph.ConnectedComponent.eq.mp heq)
    let e : {σ : V → Fin q // σ u = σ w ∧ IsConstOn A q σ} ≃
        ({c : (openGraph A).ConnectedComponent // c ≠ cw} → Fin q) :=
      { toFun := fun σ c =>
          SimpleGraph.ConnectedComponent.lift σ.1
            (fun a b p _ => (isConstOn_iff_reachable A q σ.1).mp σ.2.2 a b ⟨p⟩) c.1
        invFun := fun f =>
          ⟨fun a =>
              if h : (openGraph A).connectedComponentMk a = cw then
                f ⟨cu, hne⟩
              else
                f ⟨(openGraph A).connectedComponentMk a, h⟩,
            by
              constructor
              · simp only [cu, cw, hne, ↓reduceDIte]
              · rw [isConstOn_iff_reachable]
                intro a b hab
                have hmk : (openGraph A).connectedComponentMk a =
                    (openGraph A).connectedComponentMk b :=
                  SimpleGraph.ConnectedComponent.eq.mpr hab
                simp only [hmk]⟩
        left_inv := by
          intro σ
          apply Subtype.ext
          funext a
          by_cases h : (openGraph A).connectedComponentMk a = cw
          · simp only [h, ↓reduceDIte]
            have hreach_aw : (openGraph A).Reachable a w :=
              SimpleGraph.ConnectedComponent.eq.mp h
            have ha := (isConstOn_iff_reachable A q σ.1).mp σ.2.2 a w hreach_aw
            exact σ.2.1.trans ha.symm
          · simp only [h, ↓reduceDIte]
            rfl
        right_inv := by
          intro f
          funext ⟨c, hc⟩
          induction c using SimpleGraph.ConnectedComponent.ind with
          | _ a =>
            change (if h : (openGraph A).connectedComponentMk a = cw then f ⟨cu, hne⟩
              else f ⟨(openGraph A).connectedComponentMk a, h⟩) = f ⟨_, hc⟩
            simp only [hc, ↓reduceDIte] }
    have hcard :
        ((Finset.univ : Finset (V → Fin q)).filter fun σ => σ u = σ w ∧ IsConstOn A q σ).card =
        Nat.card {σ : V → Fin q // σ u = σ w ∧ IsConstOn A q σ} := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [hcard, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsplit :
        Nat.card (openGraph A).ConnectedComponent =
        Nat.card {c : (openGraph A).ConnectedComponent // c ≠ cw} + 1 := by
      haveI : Fintype (openGraph A).ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hcompl :
          Fintype.card {c : (openGraph A).ConnectedComponent // c ≠ cw} =
          Fintype.card (openGraph A).ConnectedComponent -
            Fintype.card {c : (openGraph A).ConnectedComponent // c = cw} :=
        Fintype.card_subtype_compl (fun c => c = cw)
      have hone : Fintype.card {c : (openGraph A).ConnectedComponent // c = cw} = 1 :=
        Fintype.card_subtype_eq cw
      have hpos : 0 < Fintype.card (openGraph A).ConnectedComponent :=
        Fintype.card_pos_iff.mpr ⟨cw⟩
      omega
    unfold numComponents
    rw [hsplit, pow_succ, mul_comm]

private lemma Z_potts_eq_Z_fk (q : ℕ) (v : ℚ) :
    Z_potts q v = Z_fk q v := by
  unfold Z_potts Z_fk fkWeight
  simp_rw [pottsWeight_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [card_constOn A q, Nat.cast_pow]

private lemma tauPotts_eq_tauFK (q : ℕ) (hq : 2 ≤ q) (v : ℚ) (hZ : Z_fk q v ≠ 0) (u w : V) :
    tauPotts q v u w = tauFK q v u w := by
  open Classical in
  have hnum :
      (q : ℚ) * (∑ σ : V → Fin q, if σ u = σ w then pottsWeight q v σ else 0) - Z_fk q v =
        ((q : ℚ) - 1) * connWeight q v u w := by
    have hsum :
        (q : ℚ) * (∑ σ : V → Fin q, if σ u = σ w then pottsWeight q v σ else 0) =
          ∑ A : Finset E,
            (if (openGraph A).Reachable u w then (q : ℚ) * fkWeight q v A else fkWeight q v A) := by
      rw [Finset.mul_sum]
      have hrew : ∀ σ : V → Fin q,
          (q : ℚ) * (if σ u = σ w then pottsWeight q v σ else 0) =
            ∑ A : Finset E, if σ u = σ w ∧ IsConstOn A q σ then (q : ℚ) * v ^ A.card else 0 := by
        intro σ
        by_cases h : σ u = σ w
        · rw [if_pos h, pottsWeight_expand, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hc : IsConstOn A q σ <;> simp [h, hc]
        · rw [if_neg h, mul_zero]
          symm
          exact Finset.sum_eq_zero fun A _ => by simp [h]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcast :
          (((Finset.univ : Finset (V → Fin q)).filter
              fun σ => σ u = σ w ∧ IsConstOn A q σ).card : ℚ) * ((q : ℚ) * v ^ A.card) =
          (((q * ((Finset.univ : Finset (V → Fin q)).filter
              fun σ => σ u = σ w ∧ IsConstOn A q σ).card : ℕ) : ℚ)) * v ^ A.card := by
        push_cast; ring
      rw [hcast, card_constOn_same A q u w]
      by_cases hr : (openGraph A).Reachable u w
      · rw [if_pos hr, if_pos hr]
        unfold fkWeight
        push_cast; ring
      · rw [if_neg hr, if_neg hr]
        unfold fkWeight
        push_cast; ring
    rw [hsum]
    unfold Z_fk connWeight
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hr : (openGraph A).Reachable u w
    · rw [if_pos hr, if_pos hr]; ring
    · rw [if_neg hr, if_neg hr]; ring
  have hq1 : ((q : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  unfold tauPotts probSame tauFK
  rw [Z_potts_eq_Z_fk q v]
  have hEq :
      (q : ℚ) * ((∑ σ : V → Fin q, if σ u = σ w then pottsWeight q v σ else 0) / Z_fk q v) - 1 =
        ((q : ℚ) - 1) * (connWeight q v u w / Z_fk q v) := by
    field_simp [hZ]
    linarith [hnum]
  rw [hEq, mul_div_cancel_left₀ _ hq1]

end PottsC4Proof

namespace Solution

open PottsC4 PottsC4Proof

theorem answer : Challenge.frozen := by
  have hZ : Z_fk 9 1 = 10008 := Z_fk_val
  have hZne : Z_fk 9 1 ≠ 0 := by rw [hZ]; norm_num
  have h02 : tauFK 9 1 0 2 = 23 / 1112 := tauFK_02_val
  have hW : ∀ w ∈ W, tauFK 9 1 0 w = 113 / 1112 ∧ tauFK 9 1 w 2 = 113 / 1112 := tauFK_W_vals
  have hsumW : ∑ w ∈ W, tauFK 9 1 0 w * tauFK 9 1 w 2 = 2 * (113 / 1112) * (113 / 1112) := by
    have h1 := hW 1 (by decide)
    have h3 := hW 3 (by decide)
    have hpair : ∑ w ∈ W, tauFK 9 1 0 w * tauFK 9 1 w 2 =
        tauFK 9 1 0 1 * tauFK 9 1 1 2 + tauFK 9 1 0 3 * tauFK 9 1 3 2 := by
      unfold W
      rw [Finset.sum_pair (by decide)]
    rw [hpair, h1.1, h1.2, h3.1, h3.2]
    ring
  refine ⟨C4_separates, C4_reachable, by decide, hZ, hZne, h02, hW, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h02, hsumW]; norm_num
  · rw [h02, hsumW]; norm_num
  · exact Z_potts_eq_Z_fk 9 1
  · exact tauPotts_eq_tauFK 9 (by norm_num) 1 hZne 0 2
  · intro w _
    exact ⟨tauPotts_eq_tauFK 9 (by norm_num) 1 hZne 0 w,
      tauPotts_eq_tauFK 9 (by norm_num) 1 hZne w 2⟩

end Solution
