import LeanProject.PottsThreeColorStatement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
Exact algebraic reduction for the `2*n + 4`-vertex three-color graph `G n`:
1. Graph invariants (`card`, `Separates`, `Reachable`, `W.card`).
2. Fortuin-Kasteleyn = Potts equivalence on `G n` for every `n`, `q ≥ 2`, `v : ℚ`.
3. Exact clique-histogram reduction of `Z_potts` and `tauPotts` at `q = 3`
   to the three sums `A, B, C`.

No `sorry`, no `native_decide`, no custom axioms, and no new notation or
global instances.
-/

open scoped BigOperators

namespace PottsThreeColorReduction

open PottsThreeColor

/-! ### 1. Basic graph invariants -/

theorem card_V (n : ℕ) : Fintype.card (V n) = 2 * n + 4 := by
  simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem card_W (n : ℕ) : (W n).card = 2 := by
  unfold W vu vv
  rw [Finset.card_pair]
  simp

private def isSide0 {n : ℕ} : V n → Prop
  | Sum.inl 0 => True
  | Sum.inr (0, _) => True
  | _ => False

private lemma walk_crosses_W {n : ℕ} {a b : V n} (p : (G n).Walk a b)
    (ha : isSide0 a) (hb : ¬ isSide0 b) : ∃ w ∈ W n, w ∈ p.support := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x y z hxy q ih =>
    by_cases hy : isSide0 y
    · rcases ih hy hb with ⟨w, hwW, hwq⟩
      exact ⟨w, hwW, List.mem_cons_of_mem x hwq⟩
    · have hyW : y ∈ W n := by
        cases x with
        | inl t =>
          cases t using Fin.cases with
          | zero =>
            cases y with
            | inl t' => exact False.elim hxy
            | inr p' =>
              rcases p' with ⟨s, i⟩
              have hs : s = 0 ∨ s = 1 := by omega
              rcases hs with rfl | rfl
              · exact False.elim (hy trivial)
              · change (0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3 at hxy
                exact False.elim (by omega)
          | succ t' => exact False.elim ha
        | inr p' =>
          rcases p' with ⟨s, i⟩
          have hs : s = 0 ∨ s = 1 := by omega
          rcases hs with rfl | rfl
          · cases y with
            | inl t' =>
              change t' = 0 ∨ t' = 2 ∨ t' = 3 at hxy
              rcases hxy with rfl | rfl | rfl
              · exact False.elim (hy trivial)
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            | inr p'' =>
              rcases p'' with ⟨s', i'⟩
              have hss : (0 : Fin 2) = s' := hxy.1
              subst hss
              exact False.elim (hy trivial)
          · exact False.elim ha
      exact ⟨y, hyW, List.mem_cons_of_mem x q.start_mem_support⟩

theorem separates_G (n : ℕ) : Separates n (vx n) (vy n) (W n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vx vy; simp
  · unfold vx W vu vv; simp
  · unfold vy W vu vv; simp
  · intro p
    exact walk_crosses_W p trivial (by simp [isSide0, vy])

theorem reachable_G (n : ℕ) (hn : 0 < n) : (G n).Reachable (vx n) (vy n) := by
  let i0 : Fin n := ⟨0, hn⟩
  have h1 : (G n).Adj (vx n) (Sum.inr (0, i0)) := Or.inl rfl
  have h2 : (G n).Adj (Sum.inr (0, i0)) (vu n) := Or.inr (Or.inl rfl)
  have h3 : (G n).Adj (vu n) (Sum.inr (1, i0)) := Or.inr (Or.inl rfl)
  have h4 : (G n).Adj (Sum.inr (1, i0)) (vy n) := Or.inl rfl
  exact ((h1.reachable.trans h2.reachable).trans h3.reachable).trans h4.reachable

/-! ### 2. Fortuin-Kasteleyn = Potts equivalence on `G n` -/

private abbrev IsConstOn (n q : ℕ) (A : Finset (Sym2 (V n))) (σ : V n → Fin q) : Prop :=
  ∀ e ∈ A, (e.map σ).IsDiag

private lemma isConstOn_iff_reachable (n q : ℕ) (A : Finset (Sym2 (V n))) (σ : V n → Fin q) :
    IsConstOn n q A σ ↔ ∀ a b, (openSubgraph n A).Reachable a b → σ a = σ b := by
  constructor
  · intro h a b ⟨p⟩
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have hdiag : ((s(x, y)).map σ).IsDiag := h s(x, y) hxy.2
      have hxy_eq : σ x = σ y := by simpa [Sym2.map_mk] using hdiag
      exact hxy_eq.trans ih
  · intro h e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.isDiag_iff_proj_eq]
      by_cases hab : a = b
      · rw [hab]
      · exact h a b (SimpleGraph.Adj.reachable ⟨hab, he⟩)

private lemma pottsWeight_expand (n q : ℕ) (v : ℚ) (σ : V n → Fin q) :
    open Classical in
    pottsWeight n q v σ =
      ∑ A ∈ (G n).edgeFinset.powerset, if IsConstOn n q A σ then v ^ A.card else 0 := by
  open Classical in
  unfold pottsWeight
  rw [Finset.prod_add]
  have h1 : ∀ A ∈ (G n).edgeFinset.powerset,
      (∏ _ ∈ A, (1 : ℚ)) * (∏ e ∈ (G n).edgeFinset \ A,
        if (e.map σ).IsDiag then v else 0) =
      if IsConstOn n q ((G n).edgeFinset \ A) σ then
        v ^ ((G n).edgeFinset \ A).card else 0 := by
    intro A _
    simp only [Finset.prod_const_one, one_mul]
    by_cases h : IsConstOn n q ((G n).edgeFinset \ A) σ
    · rw [if_pos h]
      calc
        ∏ e ∈ (G n).edgeFinset \ A, (if (e.map σ).IsDiag then v else 0)
            = ∏ _ ∈ (G n).edgeFinset \ A, v := by
              refine Finset.prod_congr rfl fun e he => ?_
              rw [if_pos (h e he)]
        _ = v ^ ((G n).edgeFinset \ A).card := Finset.prod_const v
    · rw [if_neg h]
      unfold IsConstOn at h
      push Not at h
      rcases h with ⟨e, he, hne⟩
      exact Finset.prod_eq_zero he (if_neg hne)
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_bij (fun A _ => (G n).edgeFinset \ A) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powerset] at hA ⊢
    exact Finset.sdiff_subset
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [Finset.mem_powerset] at hA₁ hA₂
    have hsub1 : (G n).edgeFinset \ ((G n).edgeFinset \ A₁) = A₁ :=
      Finset.sdiff_sdiff_eq_self hA₁
    have hsub2 : (G n).edgeFinset \ ((G n).edgeFinset \ A₂) = A₂ :=
      Finset.sdiff_sdiff_eq_self hA₂
    rw [← hsub1, ← hsub2, heq]
  · intro B hB
    rw [Finset.mem_powerset] at hB
    exact ⟨(G n).edgeFinset \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hB⟩
  · intro A _
    rfl

private lemma card_constOn (n q : ℕ) (A : Finset (Sym2 (V n))) :
    open Classical in
    ((Finset.univ : Finset (V n → Fin q)).filter fun σ => IsConstOn n q A σ).card =
      q ^ numComponents n A := by
  open Classical in
  let e : {σ : V n → Fin q // IsConstOn n q A σ} ≃
      ((openSubgraph n A).ConnectedComponent → Fin q) :=
    { toFun := fun σ => SimpleGraph.ConnectedComponent.lift σ.1 (by
        intro a b p _
        exact (isConstOn_iff_reachable n q A σ.1).mp σ.2 a b ⟨p⟩)
      invFun := fun f =>
        ⟨fun a => f ((openSubgraph n A).connectedComponentMk a), by
          rw [isConstOn_iff_reachable]
          intro a b hab
          congr 1
          exact SimpleGraph.ConnectedComponent.eq.mpr hab⟩
      left_inv := by
        intro σ; apply Subtype.ext; funext a; rfl
      right_inv := by
        intro f; funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ a => rfl }
  have hcard :
      ((Finset.univ : Finset (V n → Fin q)).filter fun σ => IsConstOn n q A σ).card =
      Nat.card {σ : V n → Fin q // IsConstOn n q A σ} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  rw [hcard, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

private lemma card_constOn_same (n q : ℕ) (A : Finset (Sym2 (V n))) (a b : V n) :
    open Classical in
    q * ((Finset.univ : Finset (V n → Fin q)).filter
        fun σ => σ a = σ b ∧ IsConstOn n q A σ).card =
      if (openSubgraph n A).Reachable a b then
        q * q ^ numComponents n A
      else
        q ^ numComponents n A := by
  open Classical in
  by_cases hreach : (openSubgraph n A).Reachable a b
  · rw [if_pos hreach]
    congr 1
    have hfilt :
        ((Finset.univ : Finset (V n → Fin q)).filter
            fun σ => σ a = σ b ∧ IsConstOn n q A σ) =
        ((Finset.univ : Finset (V n → Fin q)).filter fun σ => IsConstOn n q A σ) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hconst
        exact ⟨(isConstOn_iff_reachable n q A σ).mp hconst a b hreach, hconst⟩
    rw [hfilt, card_constOn]
  · rw [if_neg hreach]
    let ca : (openSubgraph n A).ConnectedComponent := (openSubgraph n A).connectedComponentMk a
    let cb : (openSubgraph n A).ConnectedComponent := (openSubgraph n A).connectedComponentMk b
    have hne : ca ≠ cb := by
      intro heq
      exact hreach (SimpleGraph.ConnectedComponent.eq.mp heq)
    let e : {σ : V n → Fin q // σ a = σ b ∧ IsConstOn n q A σ} ≃
        ({c : (openSubgraph n A).ConnectedComponent // c ≠ cb} → Fin q) :=
      { toFun := fun σ c =>
          SimpleGraph.ConnectedComponent.lift σ.1
            (fun x y p _ => (isConstOn_iff_reachable n q A σ.1).mp σ.2.2 x y ⟨p⟩) c.1
        invFun := fun f =>
          ⟨fun x =>
              if h : (openSubgraph n A).connectedComponentMk x = cb then
                f ⟨ca, hne⟩
              else
                f ⟨(openSubgraph n A).connectedComponentMk x, h⟩,
            by
              constructor
              · simp only [ca, cb, hne, ↓reduceDIte]
              · rw [isConstOn_iff_reachable]
                intro x y hxy
                have hmk : (openSubgraph n A).connectedComponentMk x =
                    (openSubgraph n A).connectedComponentMk y :=
                  SimpleGraph.ConnectedComponent.eq.mpr hxy
                simp only [hmk]⟩
        left_inv := by
          intro σ; apply Subtype.ext; funext x
          by_cases h : (openSubgraph n A).connectedComponentMk x = cb
          · simp only [h, ↓reduceDIte]
            have hxb : (openSubgraph n A).Reachable x b :=
              SimpleGraph.ConnectedComponent.eq.mp h
            have hx := (isConstOn_iff_reachable n q A σ.1).mp σ.2.2 x b hxb
            exact σ.2.1.trans hx.symm
          · simp only [h, ↓reduceDIte]; rfl
        right_inv := by
          intro f; funext ⟨c, hc⟩
          induction c using SimpleGraph.ConnectedComponent.ind with
          | _ x =>
            change (if h : (openSubgraph n A).connectedComponentMk x = cb then f ⟨ca, hne⟩
              else f ⟨(openSubgraph n A).connectedComponentMk x, h⟩) = f ⟨_, hc⟩
            simp only [hc, ↓reduceDIte] }
    have hcard :
        ((Finset.univ : Finset (V n → Fin q)).filter
            fun σ => σ a = σ b ∧ IsConstOn n q A σ).card =
        Nat.card {σ : V n → Fin q // σ a = σ b ∧ IsConstOn n q A σ} := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [hcard, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsplit :
        Nat.card (openSubgraph n A).ConnectedComponent =
        Nat.card {c : (openSubgraph n A).ConnectedComponent // c ≠ cb} + 1 := by
      haveI : Fintype (openSubgraph n A).ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hcompl :
          Fintype.card {c : (openSubgraph n A).ConnectedComponent // c ≠ cb} =
          Fintype.card (openSubgraph n A).ConnectedComponent -
            Fintype.card {c : (openSubgraph n A).ConnectedComponent // c = cb} :=
        Fintype.card_subtype_compl (fun c => c = cb)
      have hone : Fintype.card {c : (openSubgraph n A).ConnectedComponent // c = cb} = 1 :=
        Fintype.card_subtype_eq cb
      have hpos : 0 < Fintype.card (openSubgraph n A).ConnectedComponent :=
        Fintype.card_pos_iff.mpr ⟨cb⟩
      omega
    unfold numComponents
    rw [hsplit, pow_succ, mul_comm]

theorem Z_potts_eq_Z_fk (n q : ℕ) (v : ℚ) :
    Z_potts n q v = Z_fk n q v := by
  classical
  unfold Z_potts Z_fk fkWeight
  simp_rw [pottsWeight_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  calc
    _ = (((Finset.univ : Finset (V n → Fin q)).filter fun σ => IsConstOn n q A σ).card : ℚ) *
          v ^ A.card := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases h : IsConstOn n q A σ <;> simp [h]
    _ = (q : ℚ) ^ numComponents n A * v ^ A.card := by
          have hcard :
              ((Finset.univ : Finset (V n → Fin q)).filter fun σ => IsConstOn n q A σ).card =
                q ^ numComponents n A := by
            convert card_constOn n q A
          rw [hcard, Nat.cast_pow]

theorem tauPotts_eq_tauFK (n q : ℕ) (hq : 2 ≤ q) (v : ℚ) (hZ : Z_fk n q v ≠ 0) (a b : V n) :
    tauPotts n q v a b = tauFK n q v a b := by
  classical
  have hnum :
      (q : ℚ) * (∑ σ : V n → Fin q, if σ a = σ b then pottsWeight n q v σ else 0) -
          Z_fk n q v =
        ((q : ℚ) - 1) * connWeight n q v a b := by
    have hsum :
        (q : ℚ) * (∑ σ : V n → Fin q, if σ a = σ b then pottsWeight n q v σ else 0) =
          ∑ A ∈ (G n).edgeFinset.powerset,
            if (openSubgraph n A).Reachable a b then
              (q : ℚ) * fkWeight n q v A
            else
              fkWeight n q v A := by
      rw [Finset.mul_sum]
      have hrew : ∀ σ : V n → Fin q,
          (q : ℚ) * (if σ a = σ b then pottsWeight n q v σ else 0) =
            ∑ A ∈ (G n).edgeFinset.powerset,
              if σ a = σ b ∧ IsConstOn n q A σ then (q : ℚ) * v ^ A.card else 0 := by
        intro σ
        by_cases h : σ a = σ b
        · rw [if_pos h, pottsWeight_expand, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hc : IsConstOn n q A σ <;> simp [h, hc]
        · rw [if_neg h, mul_zero]
          symm
          exact Finset.sum_eq_zero fun A _ => by simp [h]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      set cVal : ℚ := (q : ℚ) * v ^ A.card
      have halign :
          (∑ x : V n → Fin q,
              if x a = x b ∧ IsConstOn n q A x then cVal else 0) =
            (((Finset.univ : Finset (V n → Fin q)).filter
                fun σ => σ a = σ b ∧ IsConstOn n q A σ).card : ℚ) * cVal := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases h : σ a = σ b ∧ IsConstOn n q A σ <;> simp [h]
      rw [show (∑ x : V n → Fin q, _) = (((Finset.univ : Finset (V n → Fin q)).filter
            fun σ => σ a = σ b ∧ IsConstOn n q A σ).card : ℚ) * cVal by
        rw [← halign]]
      dsimp only [cVal]
      have hcard_eq :
          q * ((Finset.univ : Finset (V n → Fin q)).filter
              fun σ => σ a = σ b ∧ IsConstOn n q A σ).card =
            if (openSubgraph n A).Reachable a b then
              q * q ^ numComponents n A
            else
              q ^ numComponents n A := by
        convert card_constOn_same n q A a b
      have hcast :
          (((Finset.univ : Finset (V n → Fin q)).filter
              fun σ => σ a = σ b ∧ IsConstOn n q A σ).card : ℚ) *
            ((q : ℚ) * v ^ A.card) =
          (((q * ((Finset.univ : Finset (V n → Fin q)).filter
              fun σ => σ a = σ b ∧ IsConstOn n q A σ).card : ℕ) : ℚ)) * v ^ A.card := by
        push_cast; ring
      rw [hcast, hcard_eq]
      by_cases hr : (openSubgraph n A).Reachable a b
      · rw [if_pos hr, if_pos hr]; unfold fkWeight; push_cast; ring
      · rw [if_neg hr, if_neg hr]; unfold fkWeight; push_cast; ring
    rw [hsum]
    unfold Z_fk connWeight
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hr : (openSubgraph n A).Reachable a b
    · rw [if_pos hr, if_pos hr]; ring
    · rw [if_neg hr, if_neg hr]; ring
  have hq1 : ((q : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  unfold tauPotts probSame tauFK
  rw [Z_potts_eq_Z_fk n q v]
  have hEq :
      (q : ℚ) * ((∑ σ : V n → Fin q, if σ a = σ b then pottsWeight n q v σ else 0) /
          Z_fk n q v) - 1 =
        ((q : ℚ) - 1) * (connWeight n q v a b / Z_fk n q v) := by
    field_simp [hZ]
    linarith [hnum]
  rw [hEq, mul_div_cancel_left₀ _ hq1]

/-! ### 3. Exact clique-histogram reduction at `q = 3` -/

def fRat (b : ℚ) (d i : ℕ) : ℚ :=
  b ^ (i * (i - 1) / 2 + d * i) / (i.factorial : ℚ)

def histSum (b : ℚ) (n d0 d1 d2 : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    ∑ j ∈ Finset.range (n + 1 - i),
      fRat b d0 i * fRat b d1 j * fRat b d2 (n - i - j)

def A_sum (b : ℚ) (n : ℕ) : ℚ := histSum b n 3 0 0
def B_sum (b : ℚ) (n : ℕ) : ℚ := histSum b n 2 1 0
def C_sum (b : ℚ) (n : ℕ) : ℚ := histSum b n 1 1 1

private lemma histSum_swap01 (b : ℚ) (n d0 d1 d2 : ℕ) :
    histSum b n d0 d1 d2 = histSum b n d1 d0 d2 := by
  unfold histSum
  let S : Finset ((_ : ℕ) × ℕ) :=
    (Finset.range (n + 1)).sigma fun i => Finset.range (n + 1 - i)
  have hsum : ∀ a0 a1 a2,
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        fRat b a0 i * fRat b a1 j * fRat b a2 (n - i - j)) =
      ∑ p ∈ S, fRat b a0 p.1 * fRat b a1 p.2 * fRat b a2 (n - p.1 - p.2) := by
    intro a0 a1 a2
    rw [Finset.sum_sigma']
  rw [hsum, hsum]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p1 _ p2 _ h
    cases p1; cases p2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Sigma.ext h.2 (heq_of_eq h.1)
  · intro p hp
    refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p _
    have hsub : n - p.2 - p.1 = n - p.1 - p.2 := by omega
    rw [hsub]
    ring

private lemma histSum_swap12 (b : ℚ) (n d0 d1 d2 : ℕ) :
    histSum b n d0 d1 d2 = histSum b n d0 d2 d1 := by
  unfold histSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  refine Finset.sum_bij (fun j _ => n - i - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j1 hj1 j2 hj2 h
    rw [Finset.mem_range] at hj1 hj2; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨n - i - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - i - (n - i - j) = j := by omega
    rw [hsub]
    ring

private lemma histSum_eq_of_counts (b : ℚ) (n : ℕ) (c0 c1 c2 : Fin 3) :
    let d (k : Fin 3) : ℕ :=
      (if c0 = k then 1 else 0) + (if c1 = k then 1 else 0) + (if c2 = k then 1 else 0)
    histSum b n (d 0) (d 1) (d 2) =
      if c0 = c1 ∧ c1 = c2 then A_sum b n
      else if c0 = c1 ∨ c0 = c2 ∨ c1 = c2 then B_sum b n
      else C_sum b n := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp only [A_sum, B_sum, C_sum, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      or_true, true_or, or_false, false_or, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  all_goals first
    | rfl
    | exact histSum_swap01 b n _ _ _
    | exact histSum_swap12 b n _ _ _
    | exact (histSum_swap01 b n _ _ _).trans (histSum_swap12 b n _ _ _)
    | exact (histSum_swap12 b n _ _ _).trans (histSum_swap01 b n _ _ _)
    | exact ((histSum_swap01 b n _ _ _).trans (histSum_swap12 b n _ _ _)).trans
        (histSum_swap01 b n _ _ _)

private def sideWeight (n : ℕ) (v : ℚ) (c0 c1 c2 : Fin 3) (s : Fin n → Fin 3) : ℚ :=
  let b := 1 + v
  let cnt (k : Fin 3) := ((Finset.univ : Finset (Fin n)).filter fun m => s m = k).card
  let d (k : Fin 3) :=
    (if c0 = k then 1 else 0) + (if c1 = k then 1 else 0) + (if c2 = k then 1 else 0)
  b ^ (cnt 0 * (cnt 0 - 1) / 2 + cnt 1 * (cnt 1 - 1) / 2 + cnt 2 * (cnt 2 - 1) / 2 +
       d 0 * cnt 0 + d 1 * cnt 1 + d 2 * cnt 2)

private lemma count_clique_mono (n : ℕ) (s : Fin n → Fin 3) :
    let cnt (k : Fin 3) := ((Finset.univ : Finset (Fin n)).filter fun m => s m = k).card
    ((Finset.univ : Finset (Sym2 (Fin n))).filter
        fun e => ¬ e.IsDiag ∧ (e.map s).IsDiag).card =
      cnt 0 * (cnt 0 - 1) / 2 + cnt 1 * (cnt 1 - 1) / 2 + cnt 2 * (cnt 2 - 1) / 2 := by
  intro cnt
  have hpart :
      ((Finset.univ : Finset (Sym2 (Fin n))).filter
          fun e => ¬ e.IsDiag ∧ (e.map s).IsDiag) =
      Finset.biUnion (Finset.univ : Finset (Fin 3)) fun k =>
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = k).sym2.filter fun e => ¬ e.IsDiag := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_sym2_iff, Sym2.mem_iff, Sym2.map_pair_eq, Sym2.isDiag_iff_proj_eq]
      constructor
      · rintro ⟨hne, hEq⟩
        refine ⟨s i, ?_, hne⟩
        rintro x (rfl | rfl)
        · rfl
        · exact hEq.symm
      · rintro ⟨k, hk, hne⟩
        exact ⟨hne, (hk i (Or.inl rfl)).trans (hk j (Or.inr rfl)).symm⟩
  rw [hpart, Finset.card_biUnion]
  · rw [Fin.sum_univ_three]
    have hchoose : ∀ k : Fin 3,
        (((Finset.univ : Finset (Fin n)).filter fun m => s m = k).sym2.filter
            fun e => ¬ e.IsDiag).card =
          cnt k * (cnt k - 1) / 2 := by
      intro k
      let S := (Finset.univ : Finset (Fin n)).filter fun m => s m = k
      have hcard : (S.sym2.filter fun e => ¬ e.IsDiag).card = S.card.choose 2 := by
        rw [← Finset.card_powersetCard 2 S]
        refine Finset.card_bij (fun e he => e.toFinset) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_sym2_iff] at he
          induction e using Sym2.ind with
          | _ i j =>
            simp only [Sym2.isDiag_iff_proj_eq] at he
            rw [Finset.mem_powersetCard]
            constructor
            · intro x hx
              rw [Sym2.mem_toFinset] at hx
              exact he.1 x hx
            · rw [Sym2.toFinset_mk_eq, Finset.card_pair he.2]
        · intro e1 he1 e2 he2 heq
          simp only [Finset.mem_filter] at he1 he2
          induction e1 using Sym2.ind with
          | _ a b =>
            induction e2 using Sym2.ind with
            | _ c d =>
              simp only [Sym2.toFinset_mk_eq] at heq
              have ha : a ∈ ({c, d} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self a {b}
              have hb : b ∈ ({c, d} : Finset (Fin n)) :=
                heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              simp only [Sym2.isDiag_iff_proj_eq] at he1 he2
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact False.elim (he1.2 rfl)
              · rfl
              · exact Sym2.eq_swap
              · exact False.elim (he1.2 rfl)
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          rcases Finset.card_eq_two.mp ht.2 with ⟨a, b, hab, rfl⟩
          refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
          simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff,
            Sym2.isDiag_iff_proj_eq]
          refine ⟨?_, hab⟩
          intro x hx
          rcases hx with rfl | rfl
          · exact ht.1 (Finset.mem_insert_self _ _)
          · exact ht.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [hcard, Nat.choose_two_right]
    rw [hchoose 0, hchoose 1, hchoose 2]
  · intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter, Finset.mem_sym2_iff] at he1 he2
    induction e using Sym2.ind with
    | _ i j =>
      have h1 : s i = k1 := (he1.1 i (Sym2.mem_mk_left i j)).2
      have h2 : s i = k2 := (he2.1 i (Sym2.mem_mk_left i j)).2
      exact hne (h1.symm.trans h2)

private lemma pottsWeight_factor (n : ℕ) (v : ℚ) (σ : V n → Fin 3) :
    let t : Fin 4 → Fin 3 := fun r => σ (Sum.inl r)
    let s0 : Fin n → Fin 3 := fun i => σ (Sum.inr (0, i))
    let s1 : Fin n → Fin 3 := fun i => σ (Sum.inr (1, i))
    pottsWeight n 3 v σ =
      sideWeight n v (t 0) (t 2) (t 3) s0 * sideWeight n v (t 1) (t 2) (t 3) s1 := by
  open Classical in
  intro t s0 s1
  -- Partition `(G n).edgeFinset` into four pairwise disjoint edge groups:
  -- clique 0, term-to-side-0, clique 1, term-to-side-1.
  let c0E : Finset (Sym2 (V n)) :=
    ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag).image
      (Sym2.map fun i => Sum.inr ((0 : Fin 2), i))
  let c1E : Finset (Sym2 (V n)) :=
    ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag).image
      (Sym2.map fun i => Sum.inr ((1 : Fin 2), i))
  let t0E : Finset (Sym2 (V n)) :=
    (({0, 2, 3} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin n))).image
      fun p => s(Sum.inl p.1, Sum.inr ((0 : Fin 2), p.2))
  let t1E : Finset (Sym2 (V n)) :=
    (({1, 2, 3} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin n))).image
      fun p => s(Sum.inl p.1, Sum.inr ((1 : Fin 2), p.2))
  have hE : (G n).edgeFinset = (c0E ∪ t0E) ∪ (c1E ∪ t1E) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G, adjPred,
        Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, c0E, c1E, t0E, t1E]
      cases a with
      | inl ra =>
        cases b with
        | inl rb =>
          constructor
          · exact False.elim
          · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩))
            · induction e' using Sym2.ind with | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
            · simp [Sym2.eq_iff] at he'
            · induction e' using Sym2.ind with | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
            · simp [Sym2.eq_iff] at he'
        | inr pb =>
          rcases pb with ⟨sb, ib⟩
          have hs : sb = 0 ∨ sb = 1 := by omega
          rcases hs with rfl | rfl
          · constructor
            · intro h
              left; right
              exact ⟨(ra, ib), ⟨h, trivial⟩, rfl⟩
            · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
                rcases he' with ⟨rfl, rfl⟩
                exact hr.1
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
          · constructor
            · intro h
              right; right
              exact ⟨(ra, ib), ⟨h, trivial⟩, rfl⟩
            · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
                rcases he' with ⟨rfl, rfl⟩
                exact hr.1
      | inr pa =>
        rcases pa with ⟨sa, ia⟩
        cases b with
        | inl rb =>
          have hs : sa = 0 ∨ sa = 1 := by omega
          rcases hs with rfl | rfl
          · constructor
            · intro h
              left; right
              exact ⟨(rb, ia), ⟨h, trivial⟩, Sym2.eq_swap⟩
            · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
                rcases he' with ⟨rfl, rfl⟩
                exact hr.1
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
          · constructor
            · intro h
              right; right
              exact ⟨(rb, ia), ⟨h, trivial⟩, Sym2.eq_swap⟩
            · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, hr, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
                rcases he' with ⟨rfl, rfl⟩
                exact hr.1
        | inr pb =>
          rcases pb with ⟨sb, ib⟩
          have hsa : sa = 0 ∨ sa = 1 := by omega
          have hsb : sb = 0 ∨ sb = 1 := by omega
          rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
          · constructor
            · rintro ⟨_, hne⟩
              left; left
              exact ⟨s(ia, ib), by simpa [Sym2.isDiag_iff_proj_eq] using hne, rfl⟩
            · rintro ((⟨e', hne, he'⟩ | ⟨⟨r, i⟩, _, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y =>
                  simp only [Sym2.isDiag_iff_proj_eq, Sym2.map_mk, Sym2.eq_iff,
                    Sum.inr.injEq, Prod.mk.injEq, true_and] at hne he'
                  rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨rfl, hne⟩
                  · exact ⟨rfl, Ne.symm hne⟩
              · simp [Sym2.eq_iff] at he'
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
          · constructor
            · rintro ⟨h01, _⟩; exact False.elim (by omega)
            · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
          · constructor
            · rintro ⟨h10, _⟩; exact False.elim (by omega)
            · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩) | (⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
          · constructor
            · rintro ⟨_, hne⟩
              right; left
              exact ⟨s(ia, ib), by simpa [Sym2.isDiag_iff_proj_eq] using hne, rfl⟩
            · rintro ((⟨e', _, he'⟩ | ⟨⟨r, i⟩, _, he'⟩) | (⟨e', hne, he'⟩ | ⟨⟨r, i⟩, _, he'⟩))
              · induction e' using Sym2.ind with
                | _ x y => simp [Sym2.map_mk, Sym2.eq_iff] at he'
              · simp [Sym2.eq_iff] at he'
              · induction e' using Sym2.ind with
                | _ x y =>
                  simp only [Sym2.isDiag_iff_proj_eq, Sym2.map_mk, Sym2.eq_iff,
                    Sum.inr.injEq, Prod.mk.injEq, true_and] at hne he'
                  rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨rfl, hne⟩
                  · exact ⟨rfl, Ne.symm hne⟩
              · simp [Sym2.eq_iff] at he'
  have hdisj_c0_t0 : Disjoint c0E t0E := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_image, c0E, t0E] at he1 he2
    rcases he1 with ⟨e', _, rfl⟩
    rcases he2 with ⟨⟨r, i⟩, _, heq⟩
    induction e' using Sym2.ind with
    | _ x y => simp [Sym2.map_pair_eq, Sym2.eq_iff] at heq
  have hdisj_c1_t1 : Disjoint c1E t1E := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_image, c1E, t1E] at he1 he2
    rcases he1 with ⟨e', _, rfl⟩
    rcases he2 with ⟨⟨r, i⟩, _, heq⟩
    induction e' using Sym2.ind with
    | _ x y => simp [Sym2.map_pair_eq, Sym2.eq_iff] at heq
  have hdisj_0_1 : Disjoint (c0E ∪ t0E) (c1E ∪ t1E) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_union, Finset.mem_image, c0E, t0E, c1E, t1E] at he1 he2
    rcases he1 with ⟨e1, _, rfl⟩ | ⟨⟨r1, i1⟩, _, rfl⟩
    · induction e1 using Sym2.ind with
      | _ x y =>
        rcases he2 with ⟨e2, _, heq⟩ | ⟨⟨r2, i2⟩, _, heq⟩
        · induction e2 using Sym2.ind with
          | _ a b => simp [Sym2.map_pair_eq, Sym2.eq_iff] at heq
        · simp [Sym2.map_pair_eq, Sym2.eq_iff] at heq
    · rcases he2 with ⟨e2, _, heq⟩ | ⟨⟨r2, i2⟩, _, heq⟩
      · induction e2 using Sym2.ind with
        | _ a b => simp [Sym2.map_pair_eq, Sym2.eq_iff] at heq
      · simp [Sym2.eq_iff] at heq
  -- Helper: product of `1 + if (e.map σ).IsDiag then v else 0` over an edge set is `(1 + v) ^ (#mono)`.
  have hprod_pow : ∀ S : Finset (Sym2 (V n)),
      (∏ e ∈ S, (1 + if (e.map σ).IsDiag then v else 0)) =
        (1 + v) ^ (S.filter fun e => (e.map σ).IsDiag).card := by
    intro S
    have hrew : ∀ e ∈ S,
        (1 + if (e.map σ).IsDiag then v else 0) =
          if (e.map σ).IsDiag then (1 + v) else 1 := by
      intro e _
      by_cases h : (e.map σ).IsDiag <;> simp [h]
    rw [Finset.prod_congr rfl hrew, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
  -- Evaluate clique and terminal edge monochromatic counts for side `sd`.
  have hclique_cnt : ∀ (sd : Fin 2) (s : Fin n → Fin 3),
      (∀ i, σ (Sum.inr (sd, i)) = s i) →
      ((((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag).image
          (Sym2.map fun i => Sum.inr (sd, i))).filter fun e => (e.map σ).IsDiag).card =
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 0).card *
          (((Finset.univ : Finset (Fin n)).filter fun m => s m = 0).card - 1) / 2 +
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 1).card *
          (((Finset.univ : Finset (Fin n)).filter fun m => s m = 1).card - 1) / 2 +
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 2).card *
          (((Finset.univ : Finset (Fin n)).filter fun m => s m = 2).card - 1) / 2 := by
    intro sd s hs
    rw [← count_clique_mono n s]
    have hinj : Function.Injective (Sym2.map fun i : Fin n => (Sum.inr (sd, i) : V n)) := by
      apply Sym2.map.injective
      intro a b hab
      simpa using hab
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Sym2.map_pair_eq, Sym2.isDiag_iff_proj_eq, hs]
  have hterm_cnt : ∀ (sd : Fin 2) (r0 r1 r2 : Fin 4)
      (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr12 : r1 ≠ r2) (s : Fin n → Fin 3),
      (∀ i, σ (Sum.inr (sd, i)) = s i) →
      ((((({r0, r1, r2} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin n))).image
          fun p => s(Sum.inl p.1, Sum.inr (sd, p.2))).filter fun e => (e.map σ).IsDiag).card) =
        ((if t r0 = 0 then 1 else 0) + (if t r1 = 0 then 1 else 0) + (if t r2 = 0 then 1 else 0)) *
          ((Finset.univ : Finset (Fin n)).filter fun m => s m = 0).card +
        ((if t r0 = 1 then 1 else 0) + (if t r1 = 1 then 1 else 0) + (if t r2 = 1 then 1 else 0)) *
          ((Finset.univ : Finset (Fin n)).filter fun m => s m = 1).card +
        ((if t r0 = 2 then 1 else 0) + (if t r1 = 2 then 1 else 0) + (if t r2 = 2 then 1 else 0)) *
          ((Finset.univ : Finset (Fin n)).filter fun m => s m = 2).card := by
    intro sd r0 r1 r2 hr01 hr02 hr12 s hs
    have hinj : Function.Injective
        (fun p : Fin 4 × Fin n => s((Sum.inl p.1 : V n), Sum.inr (sd, p.2))) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
        false_and, or_false] at heq
      exact Prod.ext heq.1 heq.2.2
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have hcard_eq :
        ((({r0, r1, r2} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin n))).filter
            fun p => (s((Sum.inl p.1 : V n), Sum.inr (sd, p.2)).map σ).IsDiag).card =
        ∑ r ∈ ({r0, r1, r2} : Finset (Fin 4)),
          ((Finset.univ : Finset (Fin n)).filter fun i => t r = s i).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sym2.map_pair_eq, Sym2.isDiag_iff_proj_eq, hs, t]
    rw [hcard_eq, Finset.sum_insert (by simp [hr01, hr02]), Finset.sum_insert (by simp [hr12]),
      Finset.sum_singleton]
    have hsplit : ∀ r : Fin 4,
        ((Finset.univ : Finset (Fin n)).filter fun i => t r = s i).card =
          (if t r = 0 then 1 else 0) * ((Finset.univ : Finset (Fin n)).filter fun m => s m = 0).card +
          (if t r = 1 then 1 else 0) * ((Finset.univ : Finset (Fin n)).filter fun m => s m = 1).card +
          (if t r = 2 then 1 else 0) * ((Finset.univ : Finset (Fin n)).filter fun m => s m = 2).card := by
      intro r
      have htr : t r = 0 ∨ t r = 1 ∨ t r = 2 := by omega
      rcases htr with h0 | h1 | h2
      · simp [h0, eq_comm]
      · simp [h1, eq_comm]
      · simp [h2, eq_comm]
    rw [hsplit r0, hsplit r1, hsplit r2]
    ring
  unfold pottsWeight
  rw [hE, Finset.prod_union hdisj_0_1, Finset.prod_union hdisj_c0_t0, Finset.prod_union hdisj_c1_t1]
  rw [hprod_pow c0E, hprod_pow t0E, hprod_pow c1E, hprod_pow t1E]
  rw [← pow_add, ← pow_add]
  have hc0 := hclique_cnt 0 s0 (fun _ => rfl)
  have hc1 := hclique_cnt 1 s1 (fun _ => rfl)
  have ht0 := hterm_cnt 0 0 2 3 (by decide) (by decide) (by decide) s0 (fun _ => rfl)
  have ht1 := hterm_cnt 1 1 2 3 (by decide) (by decide) (by decide) s1 (fun _ => rfl)
  dsimp only [c0E, t0E, c1E, t1E] at *
  rw [hc0, ht0, hc1, ht1]
  unfold sideWeight
  congr 1 <;> (congr 1; ring)

private lemma card_hist_fiber (n i j : ℕ) (hij : i + j ≤ n) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter fun s =>
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 0).card = i ∧
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 1).card = j).card =
      n.choose i * (n - i).choose j := by
  let P := ((Finset.univ : Finset (Fin n)).powersetCard i).sigma fun S0 =>
    ((Finset.univ \ S0).powersetCard j)
  have hPcard : P.card = n.choose i * (n - i).choose j := by
    rw [Finset.card_sigma]
    have hinner : ∀ S0 ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ((Finset.univ \ S0).powersetCard j).card = (n - i).choose j := by
      intro S0 hS0
      rw [Finset.mem_powersetCard] at hS0
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hS0.2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hPcard]
  refine Finset.card_bij
    (fun s _ => ⟨(Finset.univ : Finset (Fin n)).filter fun m => s m = 0,
                 (Finset.univ : Finset (Fin n)).filter fun m => s m = 1⟩)
    ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [P, Finset.mem_sigma, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hs.1⟩, ?_, hs.2⟩
    intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hm ⊢
    rw [hm]; decide
  · intro s1 _ s2 _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    funext m
    have h0 : s1 m = 0 ↔ s2 m = 0 := by
      have := Finset.ext_iff.mp heq.1 m
      simpa using this
    have h1 : s1 m = 1 ↔ s2 m = 1 := by
      have := Finset.ext_iff.mp heq.2 m
      simpa using this
    have hs1 : s1 m = 0 ∨ s1 m = 1 ∨ s1 m = 2 := by omega
    have hs2 : s2 m = 0 ∨ s2 m = 1 ∨ s2 m = 2 := by omega
    rcases hs1 with h | h | h
    · rw [h, (h0.mp h).symm]
    · rw [h, (h1.mp h).symm]
    · rcases hs2 with h' | h' | h'
      · exact False.elim (by rw [h0.mpr h'] at h; exact absurd h (by decide))
      · exact False.elim (by rw [h1.mpr h'] at h; exact absurd h (by decide))
      · rw [h, h']
  · intro ⟨S0, S1⟩ hmem
    simp only [P, Finset.mem_sigma, Finset.mem_powersetCard] at hmem
    let s : Fin n → Fin 3 := fun m => if m ∈ S0 then 0 else if m ∈ S1 then 1 else 2
    have hS0 : (Finset.univ : Finset (Fin n)).filter (fun m => s m = 0) = S0 := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases h0 : m ∈ S0
      · simp [h0]
      · by_cases h1 : m ∈ S1 <;> simp [h0, h1]
    have hS1 : (Finset.univ : Finset (Fin n)).filter (fun m => s m = 1) = S1 := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases h0 : m ∈ S0
      · have hnot1 : m ∉ S1 := fun hm1 =>
          (Finset.mem_sdiff.mp (hmem.2.1 hm1)).2 h0
        simp [h0, hnot1]
      · by_cases h1 : m ∈ S1 <;> simp [h0, h1]
    refine ⟨s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [hS0, hmem.1.2], by rw [hS1, hmem.2.2]⟩
    · exact Sigma.ext hS0 (heq_of_eq hS1)

private lemma sum_sideWeight_eq (n : ℕ) (v : ℚ) (c0 c1 c2 : Fin 3) :
    let d (k : Fin 3) : ℕ :=
      (if c0 = k then 1 else 0) + (if c1 = k then 1 else 0) + (if c2 = k then 1 else 0)
    (∑ s : Fin n → Fin 3, sideWeight n v c0 c1 c2 s) =
      (n.factorial : ℚ) * histSum (1 + v) n (d 0) (d 1) (d 2) := by
  intro d
  let b := 1 + v
  let cnt0 (s : Fin n → Fin 3) := ((Finset.univ : Finset (Fin n)).filter fun m => s m = 0).card
  let cnt1 (s : Fin n → Fin 3) := ((Finset.univ : Finset (Fin n)).filter fun m => s m = 1).card
  let cnt2 (s : Fin n → Fin 3) := ((Finset.univ : Finset (Fin n)).filter fun m => s m = 2).card
  have hsum_cnt : ∀ s, cnt0 s + cnt1 s + cnt2 s = n := by
    intro s
    have hpart : (Finset.univ : Finset (Fin n)) =
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 0) ∪
        (((Finset.univ : Finset (Fin n)).filter fun m => s m = 1) ∪
         ((Finset.univ : Finset (Fin n)).filter fun m => s m = 2)) := by
      ext m; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hd12 : Disjoint
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 1)
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 2) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    have hd012 : Disjoint
        ((Finset.univ : Finset (Fin n)).filter fun m => s m = 0)
        (((Finset.univ : Finset (Fin n)).filter fun m => s m = 1) ∪
         ((Finset.univ : Finset (Fin n)).filter fun m => s m = 2)) := by
      rw [Finset.disjoint_left]; intro m h0 h12
      simp only [Finset.mem_union, Finset.mem_filter] at h0 h12; omega
    have hcard := congr_arg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd12] at hcard
    dsimp only [cnt0, cnt1, cnt2]
    omega
  let S : Finset ((_ : ℕ) × ℕ) :=
    (Finset.range (n + 1)).sigma fun i => Finset.range (n + 1 - i)
  have hfiber :
      (∑ s : Fin n → Fin 3, sideWeight n v c0 c1 c2 s) =
      ∑ p ∈ S, ∑ s ∈ (Finset.univ : Finset (Fin n → Fin 3)).filter
          (fun s => (⟨cnt0 s, cnt1 s⟩ : (_ : ℕ) × ℕ) = p), sideWeight n v c0 c1 c2 s := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun s => (⟨cnt0 s, cnt1 s⟩ : (_ : ℕ) × ℕ)) (t := S)]
    intro s _
    have hsc := hsum_cnt s
    simp only [S, Finset.mem_sigma, Finset.mem_range]
    omega
  rw [hfiber]
  unfold histSum
  rw [Finset.mul_sum]
  have hsig :
      (∑ i ∈ Finset.range (n + 1), (n.factorial : ℚ) *
        ∑ j ∈ Finset.range (n + 1 - i), fRat (1 + v) (d 0) i * fRat (1 + v) (d 1) j *
          fRat (1 + v) (d 2) (n - i - j)) =
      ∑ p ∈ S, (n.factorial : ℚ) * (fRat (1 + v) (d 0) p.1 * fRat (1 + v) (d 1) p.2 *
          fRat (1 + v) (d 2) (n - p.1 - p.2)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
  rw [hsig]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases p with ⟨i, j⟩
  simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
  have hij : i + j ≤ n := by omega
  have hconst : ∀ s ∈ (Finset.univ : Finset (Fin n → Fin 3)).filter
      (fun s => (⟨cnt0 s, cnt1 s⟩ : (_ : ℕ) × ℕ) = ⟨i, j⟩),
      sideWeight n v c0 c1 c2 s =
        b ^ (i * (i - 1) / 2 + d 0 * i) *
        b ^ (j * (j - 1) / 2 + d 1 * j) *
        b ^ ((n - i - j) * (n - i - j - 1) / 2 + d 2 * (n - i - j)) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.inj_iff, heq_eq_eq] at hs
    have h2 : cnt2 s = n - i - j := by have := hsum_cnt s; omega
    unfold sideWeight
    change b ^ (cnt0 s * (cnt0 s - 1) / 2 + cnt1 s * (cnt1 s - 1) / 2 +
        cnt2 s * (cnt2 s - 1) / 2 + d 0 * cnt0 s + d 1 * cnt1 s + d 2 * cnt2 s) = _
    rw [hs.1, hs.2, h2, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq :
      ((Finset.univ : Finset (Fin n → Fin 3)).filter
          fun s => (⟨cnt0 s, cnt1 s⟩ : (_ : ℕ) × ℕ) = ⟨i, j⟩) =
      ((Finset.univ : Finset (Fin n → Fin 3)).filter fun s => cnt0 s = i ∧ cnt1 s = j) := by
    ext s; simp [Sigma.mk.inj_iff]
  rw [hfilt_eq, card_hist_fiber n i j hij]
  -- Now match `(n.choose i * (n - i).choose j : ℚ)` with `n! / (i! * j! * (n - i - j)!)`.
  have hmul : (n.choose i * (n - i).choose j) *
      (i.factorial * j.factorial * (n - i - j).factorial) = n.factorial := by
    have h1 : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2 : (n - i).choose j * j.factorial * (n - i - j).factorial = (n - i).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    calc
      (n.choose i * (n - i).choose j) *
          (i.factorial * j.factorial * (n - i - j).factorial)
          = n.choose i * i.factorial *
              ((n - i).choose j * j.factorial * (n - i - j).factorial) := by ring
      _ = n.choose i * i.factorial * (n - i).factorial := by rw [h2]
      _ = n.factorial := h1
  have hmulQ : ((n.choose i * (n - i).choose j : ℕ) : ℚ) *
      ((i.factorial : ℚ) * (j.factorial : ℚ) * ((n - i - j).factorial : ℚ)) =
      (n.factorial : ℚ) := by
    exact_mod_cast hmul
  have hf1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((n - i - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoeff : ((n.choose i * (n - i).choose j : ℕ) : ℚ) =
      (n.factorial : ℚ) /
        ((i.factorial : ℚ) * (j.factorial : ℚ) * ((n - i - j).factorial : ℚ)) := by
    field_simp [hf1, hf2, hf3]
    linarith [hmulQ]
  unfold fRat
  rw [hcoeff]
  change _ = (n.factorial : ℚ) * _
  field_simp [hf1, hf2, hf3]
  ring

private def sideVal (A B C : ℚ) (c0 c1 c2 : Fin 3) : ℚ :=
  if c0 = c1 ∧ c1 = c2 then A
  else if c0 = c1 ∨ c0 = c2 ∨ c1 = c2 then B
  else C

private lemma sum_potts_by_term (n : ℕ) (v : ℚ) (P : (Fin 4 → Fin 3) → Prop) [DecidablePred P] :
    (∑ σ : V n → Fin 3, if P (fun r => σ (Sum.inl r)) then pottsWeight n 3 v σ else 0) =
      (n.factorial : ℚ) ^ 2 *
        ∑ t : Fin 4 → Fin 3,
          if P t then
            sideVal (A_sum (1 + v) n) (B_sum (1 + v) n) (C_sum (1 + v) n) (t 0) (t 2) (t 3) *
            sideVal (A_sum (1 + v) n) (B_sum (1 + v) n) (C_sum (1 + v) n) (t 1) (t 2) (t 3)
          else 0 := by
  let eSplit : (V n → Fin 3) ≃ (Fin 4 → Fin 3) × (Fin n → Fin 3) × (Fin n → Fin 3) :=
    { toFun := fun σ => (fun r => σ (Sum.inl r),
                         fun i => σ (Sum.inr (0, i)),
                         fun i => σ (Sum.inr (1, i)))
      invFun := fun ⟨t, s0, s1⟩ x => match x with
        | Sum.inl r => t r
        | Sum.inr (0, i) => s0 i
        | Sum.inr (1, i) => s1 i
      left_inv := by
        intro σ; funext x
        cases x with
        | inl r => rfl
        | inr p =>
          rcases p with ⟨sd, i⟩
          have hs : sd = 0 ∨ sd = 1 := by omega
          rcases hs with rfl | rfl <;> rfl
      right_inv := by
        rintro ⟨t, s0, s1⟩; rfl }
  rw [← Equiv.sum_comp eSplit.symm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : P t
  · rw [if_pos ht]
    have hrew : ∀ s0 s1 : Fin n → Fin 3,
        (if P (fun r => eSplit.symm (t, s0, s1) (Sum.inl r)) then
            pottsWeight n 3 v (eSplit.symm (t, s0, s1)) else 0) =
          sideWeight n v (t 0) (t 2) (t 3) s0 * sideWeight n v (t 1) (t 2) (t 3) s1 := by
      intro s0 s1
      have hP : P (fun r => eSplit.symm (t, s0, s1) (Sum.inl r)) := ht
      rw [if_pos hP]
      exact pottsWeight_factor n v (eSplit.symm (t, s0, s1))
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_sideWeight_eq n v (t 0) (t 2) (t 3), sum_sideWeight_eq n v (t 1) (t 2) (t 3)]
    rw [histSum_eq_of_counts (1 + v) n (t 0) (t 2) (t 3),
        histSum_eq_of_counts (1 + v) n (t 1) (t 2) (t 3)]
    unfold sideVal
    ring
  · rw [if_neg ht, mul_zero]
    refine Finset.sum_eq_zero fun s0 _ => Finset.sum_eq_zero fun s1 _ => ?_
    have hP : ¬ P (fun r => eSplit.symm (t, s0, s1) (Sum.inl r)) := ht
    rw [if_neg hP]

private def mkTerm (p : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 4 → Fin 3 :=
  fun r => match r with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2.1
    | ⟨3, _⟩ => p.2.2.2

private def termEquiv : (Fin 4 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 where
  toFun t := (t 0, t 1, t 2, t 3)
  invFun := mkTerm
  left_inv t := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

private lemma sum_term_all (A B C : ℚ) :
    (∑ t : Fin 4 → Fin 3,
      sideVal A B C (t 0) (t 2) (t 3) * sideVal A B C (t 1) (t 2) (t 3)) =
      3 * ((A + 2 * B) ^ 2 + 2 * (2 * B + C) ^ 2) := by
  rw [← Equiv.sum_comp termEquiv.symm]
  change (∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      sideVal A B C p.1 p.2.2.1 p.2.2.2 * sideVal A B C p.2.1 p.2.2.1 p.2.2.2) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, sideVal,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true, true_or,
    or_false, false_or, ↓reduceIte]
  ring

private lemma sum_term_same_01 (A B C : ℚ) :
    (∑ t : Fin 4 → Fin 3,
      if t 0 = t 1 then
        sideVal A B C (t 0) (t 2) (t 3) * sideVal A B C (t 1) (t 2) (t 3)
      else 0) =
      3 * (A ^ 2 + 6 * B ^ 2 + 2 * C ^ 2) := by
  rw [← Equiv.sum_comp termEquiv.symm]
  change (∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      if p.1 = p.2.1 then
        sideVal A B C p.1 p.2.2.1 p.2.2.2 * sideVal A B C p.2.1 p.2.2.1 p.2.2.2
      else 0) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, sideVal,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true, true_or,
    or_false, false_or, ↓reduceIte]
  ring

private lemma sum_term_same_02 (A B C : ℚ) :
    (∑ t : Fin 4 → Fin 3,
      if t 0 = t 2 then
        sideVal A B C (t 0) (t 2) (t 3) * sideVal A B C (t 1) (t 2) (t 3)
      else 0) =
      3 * (A * (A + 2 * B) + 2 * B * (2 * B + C)) := by
  rw [← Equiv.sum_comp termEquiv.symm]
  change (∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      if p.1 = p.2.2.1 then
        sideVal A B C p.1 p.2.2.1 p.2.2.2 * sideVal A B C p.2.1 p.2.2.1 p.2.2.2
      else 0) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, sideVal,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true, true_or,
    or_false, false_or, ↓reduceIte]
  ring

private lemma sum_term_same_21 (A B C : ℚ) :
    (∑ t : Fin 4 → Fin 3,
      if t 2 = t 1 then
        sideVal A B C (t 0) (t 2) (t 3) * sideVal A B C (t 1) (t 2) (t 3)
      else 0) =
      3 * (A * (A + 2 * B) + 2 * B * (2 * B + C)) := by
  rw [← Equiv.sum_comp termEquiv.symm]
  change (∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      if p.2.2.1 = p.2.1 then
        sideVal A B C p.1 p.2.2.1 p.2.2.2 * sideVal A B C p.2.1 p.2.2.1 p.2.2.2
      else 0) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, sideVal,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true, true_or,
    or_false, false_or, ↓reduceIte]
  ring

private lemma sum_term_same_03 (A B C : ℚ) :
    (∑ t : Fin 4 → Fin 3,
      if t 0 = t 3 then
        sideVal A B C (t 0) (t 2) (t 3) * sideVal A B C (t 1) (t 2) (t 3)
      else 0) =
      3 * (A * (A + 2 * B) + 2 * B * (2 * B + C)) := by
  rw [← Equiv.sum_comp termEquiv.symm]
  change (∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      if p.1 = p.2.2.2 then
        sideVal A B C p.1 p.2.2.1 p.2.2.2 * sideVal A B C p.2.1 p.2.2.1 p.2.2.2
      else 0) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, sideVal,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true, true_or,
    or_false, false_or, ↓reduceIte]
  ring

private lemma sum_term_same_31 (A B C : ℚ) :
    (∑ t : Fin 4 → Fin 3,
      if t 3 = t 1 then
        sideVal A B C (t 0) (t 2) (t 3) * sideVal A B C (t 1) (t 2) (t 3)
      else 0) =
      3 * (A * (A + 2 * B) + 2 * B * (2 * B + C)) := by
  rw [← Equiv.sum_comp termEquiv.symm]
  change (∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      if p.2.2.2 = p.2.1 then
        sideVal A B C p.1 p.2.2.1 p.2.2.2 * sideVal A B C p.2.1 p.2.2.1 p.2.2.2
      else 0) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, sideVal,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true, true_or,
    or_false, false_or, ↓reduceIte]
  ring

theorem Z_potts_three_formula (n : ℕ) (v : ℚ) :
    let A := A_sum (1 + v) n
    let B := B_sum (1 + v) n
    let C := C_sum (1 + v) n
    Z_potts n 3 v = 3 * (n.factorial : ℚ) ^ 2 * ((A + 2 * B) ^ 2 + 2 * (2 * B + C) ^ 2) := by
  intro A B C
  have h := sum_potts_by_term n v (fun _ => True)
  simp only [↓reduceIte] at h
  unfold Z_potts
  rw [h, sum_term_all A B C]
  ring

theorem histSum_pos {b : ℚ} (hb : 0 < b) (n d0 d1 d2 : ℕ) : 0 < histSum b n d0 d1 d2 := by
  unfold histSum
  have hterm_pos : ∀ i j, 0 < fRat b d0 i * fRat b d1 j * fRat b d2 (n - i - j) := by
    intro i j
    have hf : ∀ d m, 0 < fRat b d m := by
      intro d m
      unfold fRat
      exact div_pos (pow_pos hb _) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    exact mul_pos (mul_pos (hf d0 i) (hf d1 j)) (hf d2 (n - i - j))
  have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have h0pos : 0 < ∑ j ∈ Finset.range (n + 1 - 0),
      fRat b d0 0 * fRat b d1 j * fRat b d2 (n - 0 - j) :=
    Finset.sum_pos (fun j _ => hterm_pos 0 j) ⟨0, Finset.mem_range.mpr (by omega)⟩
  exact Finset.sum_pos (fun i hi =>
    Finset.sum_pos (fun j _ => hterm_pos i j)
      ⟨0, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)⟩) ⟨0, hmem0⟩

theorem Z_fk_three_ne_zero (n : ℕ) {v : ℚ} (hb : 0 < 1 + v) : Z_fk n 3 v ≠ 0 := by
  have h3 : Z_fk n 3 v = Z_potts n 3 v := (Z_potts_eq_Z_fk n 3 v).symm
  rw [h3, Z_potts_three_formula]
  have hA : 0 < A_sum (1 + v) n := histSum_pos hb n 3 0 0
  have hB : 0 < B_sum (1 + v) n := histSum_pos hb n 2 1 0
  have hC : 0 < C_sum (1 + v) n := histSum_pos hb n 1 1 1
  have hfac : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpos : 0 < 3 * (n.factorial : ℚ) ^ 2 *
      ((A_sum (1 + v) n + 2 * B_sum (1 + v) n) ^ 2 +
        2 * (2 * B_sum (1 + v) n + C_sum (1 + v) n) ^ 2) := by
    positivity
  exact ne_of_gt hpos

theorem tauPotts_xy_formula (n : ℕ) {v : ℚ} (hb : 0 < 1 + v) :
    let A := A_sum (1 + v) n
    let B := B_sum (1 + v) n
    let C := C_sum (1 + v) n
    let S := A + 2 * B
    let D := 2 * B + C
    let X := A - B
    let Y := B - C
    tauPotts n 3 v (vx n) (vy n) = (X ^ 2 + 2 * Y ^ 2) / (S ^ 2 + 2 * D ^ 2) := by
  intro A B C S D X Y
  have hZ := Z_potts_three_formula n v
  have hZne : Z_potts n 3 v ≠ 0 := by
    rw [Z_potts_eq_Z_fk]; exact Z_fk_three_ne_zero n hb
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hSD_ne : S ^ 2 + 2 * D ^ 2 ≠ 0 := by
    intro h0
    apply hZne
    rw [hZ]
    change 3 * (n.factorial : ℚ) ^ 2 * (S ^ 2 + 2 * D ^ 2) = 0
    rw [h0]; ring
  have hsame : (∑ σ : V n → Fin 3, if σ (vx n) = σ (vy n) then pottsWeight n 3 v σ else 0) =
      (n.factorial : ℚ) ^ 2 * (3 * (A ^ 2 + 6 * B ^ 2 + 2 * C ^ 2)) := by
    have h := sum_potts_by_term n v (fun t => t 0 = t 1)
    rw [sum_term_same_01 A B C] at h
    exact h
  unfold tauPotts probSame
  rw [hsame, hZ]
  change ((3 : ℚ) * ((n.factorial : ℚ) ^ 2 * (3 * (A ^ 2 + 6 * B ^ 2 + 2 * C ^ 2)) /
      (3 * (n.factorial : ℚ) ^ 2 * (S ^ 2 + 2 * D ^ 2))) - 1) / ((3 : ℚ) - 1) =
    (X ^ 2 + 2 * Y ^ 2) / (S ^ 2 + 2 * D ^ 2)
  field_simp [hfac_ne, hSD_ne]
  dsimp only [S, D, X, Y]
  ring

theorem tauPotts_cross_formula (n : ℕ) {v : ℚ} (hb : 0 < 1 + v) :
    let A := A_sum (1 + v) n
    let B := B_sum (1 + v) n
    let C := C_sum (1 + v) n
    let S := A + 2 * B
    let D := 2 * B + C
    let X := A - B
    let Y := B - C
    ∀ w ∈ W n,
      tauPotts n 3 v (vx n) w = (X * S + Y * D) / (S ^ 2 + 2 * D ^ 2) ∧
      tauPotts n 3 v w (vy n) = (X * S + Y * D) / (S ^ 2 + 2 * D ^ 2) := by
  intro A B C S D X Y w hw
  have hZ := Z_potts_three_formula n v
  have hZne : Z_potts n 3 v ≠ 0 := by
    rw [Z_potts_eq_Z_fk]; exact Z_fk_three_ne_zero n hb
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hSD_ne : S ^ 2 + 2 * D ^ 2 ≠ 0 := by
    intro h0; apply hZne; rw [hZ]
    change 3 * (n.factorial : ℚ) ^ 2 * (S ^ 2 + 2 * D ^ 2) = 0
    rw [h0]; ring
  have hprove : ∀ (a b : V n),
      (∑ σ : V n → Fin 3, if σ a = σ b then pottsWeight n 3 v σ else 0) =
        (n.factorial : ℚ) ^ 2 * (3 * (A * (A + 2 * B) + 2 * B * (2 * B + C))) →
      tauPotts n 3 v a b = (X * S + Y * D) / (S ^ 2 + 2 * D ^ 2) := by
    intro a b hsame
    unfold tauPotts probSame
    rw [hsame, hZ]
    change ((3 : ℚ) * ((n.factorial : ℚ) ^ 2 * (3 * (A * (A + 2 * B) + 2 * B * (2 * B + C))) /
        (3 * (n.factorial : ℚ) ^ 2 * (S ^ 2 + 2 * D ^ 2))) - 1) / ((3 : ℚ) - 1) =
      (X * S + Y * D) / (S ^ 2 + 2 * D ^ 2)
    field_simp [hfac_ne, hSD_ne]
    dsimp only [S, D, X, Y]
    ring
  have hw_cases : w = vu n ∨ w = vv n := by simpa [W] using hw
  rcases hw_cases with rfl | rfl
  · constructor
    · apply hprove
      have h := sum_potts_by_term n v (fun t => t 0 = t 2)
      rw [sum_term_same_02 A B C] at h
      exact h
    · apply hprove
      have h := sum_potts_by_term n v (fun t => t 2 = t 1)
      rw [sum_term_same_21 A B C] at h
      exact h
  · constructor
    · apply hprove
      have h := sum_potts_by_term n v (fun t => t 0 = t 3)
      rw [sum_term_same_03 A B C] at h
      exact h
    · apply hprove
      have h := sum_potts_by_term n v (fun t => t 3 = t 1)
      rw [sum_term_same_31 A B C] at h
      exact h

end PottsThreeColorReduction
