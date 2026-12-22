import SixBits

namespace SixFallback

open SixUpdates SixMacro SixBits

def closed {n : ℕ} : Phase n → Prop
  | .block .. => False
  | _ => True

def Inv {n : ℕ} (q : State n) (v : Store) : Prop :=
  (q.phase ≠ .scaling → v (group true) ≤ 0) ∧ (closed q.phase → v scratch = 0)

private theorem stay (v : Store) : stepInt v .stay = v := by
  funext i
  simp [stepInt, Action.plan, Assignment.int]

private theorem sink (v : Store) : stepInt v .sink = fun _ => 0 := rfl

private theorem scratch_base (v : Store) :
    stepInt v .stay scratch = v scratch ∧
    stepInt v .startDrain scratch = v scratch ∧
    stepInt v .endTrial scratch = 0 ∧
    (∀ j p a, stepInt v (.commit j p a) scratch = 0) ∧
    (∀ a, stepInt v (.scale a) scratch = v scratch) := by
  refine ⟨by rw [stay], by simp [stepInt, Action.plan, Assignment.int, scratch, x],
    by simp [stepInt, Action.plan, Assignment.int, scratch, score, group], ?_, ?_⟩
  · intro j p a
    cases j <;> simp [stepInt, Action.plan, Assignment.int, scratch, x]
  · intro a
    cases a <;> simp [stepInt, Action.plan, Assignment.int, scratch, group]

private theorem prefix_base (v : Store) (hv : v (group true) ≤ 0) :
    stepInt v .stay (group true) ≤ 0 ∧
    stepInt v .startDrain (group true) ≤ 0 ∧
    stepInt v .endTrial (group true) ≤ 0 ∧
    stepInt v .openDrain (group true) ≤ 0 ∧
    (∀ p, stepInt v (.openBody p) (group true) ≤ 0) ∧
    (∀ j, stepInt v (.field j) (group true) ≤ 0) ∧
    (∀ j first a, stepInt v (.slack j first a) (group true) ≤ 0) ∧
    (∀ j p a, stepInt v (.commit j p a) (group true) ≤ 0) := by
  refine ⟨by rw [stay]; exact hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [stepInt, Action.plan, Assignment.int, group, x] using hv
  · simpa [stepInt, Action.plan, Assignment.int, group, score] using hv
  · simpa [stepInt, Action.plan, Assignment.int, group, score, x] using hv
  · intro p
    simpa [stepInt, Action.plan, Assignment.int, group, score] using hv
  · intro j
    cases j <;> simpa [stepInt, Action.plan, Assignment.int, group, x, scratch] using hv
  · intro j first a
    have h : stepInt v (.slack j first a) (group true) = v (group true) - 1 := by
      simp [stepInt, Action.plan, Assignment.int, sub_eq_add_neg]
    omega
  · intro j p a
    cases j <;> cases p <;>
      simp [stepInt, Action.plan, Assignment.int, group, x, scratch, min_le_iff] at * <;> omega

private theorem inv_dead (n : ℕ) (v : Store) :
    Inv (dead n).1 (stepInt v (dead n).2) := by simp [Inv, dead, closed, sink]

private theorem inv_block {n : ℕ} {p : Port n} {c : SixBlocks.Change} {k : Stage}
    {b : Bool} {f : Flags} {a : Bool} {v : Store} (h : v (group true) ≤ 0) :
    Inv (⟨.block p c k b, f, a⟩ : State n) v := by simp [Inv, closed, h]

private theorem inv_ready {n : ℕ} {p : Port n} {f : Flags} {a : Bool} {v : Store}
    (hg : v (group true) ≤ 0) (hb : v scratch = 0) :
    Inv (⟨.ready p, f, a⟩ : State n) v := by simp [Inv, closed, hg, hb]

theorem inv_advance (D : BinaryCRA.OpDFA) (q : State D.size) (v : Store) (s : Symbol)
    (h : Inv q v) : Inv (advance D q s).1 (stepInt v (advance D q s).2) := by
  obtain ⟨ph, f, a⟩ := q
  obtain ⟨sbStay, sbStart, sbEnd, sbCommit, sbScale⟩ := scratch_base v
  cases ph with
  | ready p =>
    obtain ⟨gStay, gStart, gEnd, gDrain, gOpen, _, _, _⟩ := prefix_base v (h.1 (by simp))
    have hb : v scratch = 0 := h.2 trivial
    cases p with
    | body u fresh =>
      cases s <;> simp only [advance] <;> try exact inv_dead _ _
      · exact inv_block (gOpen _)
      · split
        · exact inv_ready gStay (sbStay.trans hb)
        · exact inv_dead _ _
      · split
        · exact inv_ready gStart (sbStart.trans hb)
        · exact inv_dead _ _
      · cases fresh
        · exact inv_dead _ _
        · simp [Inv, closed, sbStay, hb]
    | drain =>
      cases s with
      | move j p => cases j <;> cases p <;> first | exact inv_block gDrain | exact inv_dead _ _
      | test j =>
        cases j
        · simp only [advance]
          split
          · simp [Inv, closed, gStay, sbStay, hb]
          · exact inv_dead _ _
        · exact inv_dead _ _
      | _ => exact inv_dead _ _
  | block p c k seen =>
    obtain ⟨_, _, _, _, _, gField, gSlack, gCommit⟩ := prefix_base v (h.1 (by simp))
    cases k <;> cases s <;> first
      | exact inv_dead _ _
      | exact inv_block (gField _)
      | exact inv_block (gSlack _ _ _)
      | exact inv_ready (gCommit _ _ _) (sbCommit _ _ _)
  | closeOnly =>
    cases s <;> try exact inv_dead _ _
    exact inv_ready (prefix_base v (h.1 (by simp))).2.2.1 sbEnd
  | scaling =>
    cases s <;> try exact inv_dead _ _
    simp [advance, Inv, closed, sbScale, h.2 trivial]
  | sink => exact inv_dead _ _

theorem inv_deliver (D : BinaryCRA.OpDFA) (q : State D.size) (v : Store)
    (tok : Option Symbol) (h : Inv q v) :
    Inv (deliver D q tok).1 (stepInt v (deliver D q tok).2) := by
  cases tok
  · exact inv_dead _ _
  · exact inv_advance D q v _ h

theorem inv_tokens (D : BinaryCRA.OpDFA) (q : State D.size) (v : Store)
    (ts : List (Option Symbol)) (h : Inv q v) :
    let (r, w) := evalTokens D stepInt (q, v) ts
    Inv r w := by
  induction ts generalizing q v with
  | nil => exact h
  | cons t ts ih =>
    rw [evalTokens_cons]
    exact ih _ _ (inv_deliver D q v t h)

theorem inv_bits (D : BinaryCRA.OpDFA) (bits : List Bool) :
    let (q, v) := evalBits D stepInt (start D, fun _ => 0) bits
    Inv q.state v := by
  rw [eval_bits_eq D stepInt stay]
  cases h : readBits (start D).cursor bits with
  | mk p ts =>
    dsimp only
    exact inv_tokens D (initial D) (fun _ => 0) ts (by simp [Inv, initial, closed])

private theorem fallback_of_inv {n : ℕ} (q : Config n) (v : Store) (hi : Inv q.state v) :
    (∀ a, out q ≠ .final a) →
      Challenge.evalExpr (fun i => (v i : Challenge.Value)) (out q).expr ≤ 0 := by
  obtain ⟨⟨ph, f, a⟩, p⟩ := q
  have hg := hi.1
  have hb := hi.2
  cases ph <;> intro h <;>
    try simpa [out, output, SixTable.Output.expr, preOutput, Challenge.evalExpr] using hg (by simp)
  · by_cases hp : p = 0
    · exact False.elim (h a (by simp [out, output, hp]))
    · simpa [out, output, hp, SixTable.Output.expr, zeroOutput, Challenge.evalExpr] using
        (le_of_eq (hb trivial))
  · simpa [out, output, SixTable.Output.expr, zeroOutput, Challenge.evalExpr] using
      (le_of_eq (hb trivial))

theorem fallback (D : BinaryCRA.OpDFA) (bits : List Bool) :
    let (q, v) := evalBits D stepInt (start D, fun _ => 0) bits
    (∀ a, out q ≠ .final a) →
      Challenge.evalExpr (fun i => (v i : Challenge.Value)) (out q).expr ≤ 0 :=
  fallback_of_inv _ _ (inv_bits D bits)

end SixFallback

#print axioms SixFallback.fallback
