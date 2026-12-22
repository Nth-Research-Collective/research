import CircuitIR

namespace QueueCircuit

/-! Proof that `lowerSLP` preserves exact Boolean semantics (including Frame 0
absent-memory semantics `mp = false`) and produces a well-formed, acyclic,
linear-use `GateCircuit`. -/

private def evalGateStep (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (acc : List Bool × List Bool) (spec : GateSpec) : List Bool × List Bool :=
  let (pv, ce) := acc
  match spec with
  | .const1 => (pv ++ [true], ce ++ [false])
  | .unary src =>
    let v := originEff mp mi ri pv ce src
    (pv ++ [!v], ce ++ [v])
  | .nor s0 s1 =>
    let v0 := originEff mp mi ri pv ce s0
    let v1 := originEff mp mi ri pv ce s1
    (pv ++ [!(v0 || v1)], ce ++ [false])

private theorem evalGates_foldl_eq (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (gs : List GateSpec) :
    evalGates mp mi ri gs = gs.foldl (evalGateStep mp mi ri) ([], []) := by
  rw [evalGates_eq_foldl]; rfl

private theorem foldl_evalGateStep_len (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (gs : List GateSpec) (acc : List Bool × List Bool) :
    (gs.foldl (evalGateStep mp mi ri) acc).1.length = acc.1.length + gs.length ∧
    (gs.foldl (evalGateStep mp mi ri) acc).2.length = acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    rcases acc with ⟨pv, ce⟩
    cases g with
    | const1 =>
      simp only [List.foldl_cons, evalGateStep]
      obtain ⟨h1, h2⟩ := ih (pv ++ [true], ce ++ [false])
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢; omega
    | unary src =>
      simp only [List.foldl_cons, evalGateStep]
      obtain ⟨h1, h2⟩ := ih (pv ++ [!originEff mp mi ri pv ce src], ce ++ [originEff mp mi ri pv ce src])
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢; omega
    | nor s0 s1 =>
      simp only [List.foldl_cons, evalGateStep]
      obtain ⟨h1, h2⟩ := ih (pv ++ [!((originEff mp mi ri pv ce s0) || (originEff mp mi ri pv ce s1))], ce ++ [false])
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢; omega

theorem evalGates_len (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool) (gs : List GateSpec) :
    (evalGates mp mi ri gs).1.length = gs.length ∧
    (evalGates mp mi ri gs).2.length = gs.length := by
  rw [evalGates_foldl_eq]
  simpa using foldl_evalGateStep_len mp mi ri gs ([], [])

private theorem foldl_evalGateStep_prefix (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (gs : List GateSpec) (acc : List Bool × List Bool) :
    (∀ k < acc.1.length, (gs.foldl (evalGateStep mp mi ri) acc).1[k]? = acc.1[k]?) ∧
    (∀ k < acc.2.length, (gs.foldl (evalGateStep mp mi ri) acc).2[k]? = acc.2[k]?) := by
  induction gs generalizing acc with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    rcases acc with ⟨pv, ce⟩
    cases g with
    | const1 =>
      simp only [List.foldl_cons, evalGateStep]
      obtain ⟨h1, h2⟩ := ih (pv ++ [true], ce ++ [false])
      exact ⟨fun k hk => by rw [h1 k (by simp; omega), List.getElem?_append_left hk],
             fun k hk => by rw [h2 k (by simp; omega), List.getElem?_append_left hk]⟩
    | unary src =>
      simp only [List.foldl_cons, evalGateStep]
      obtain ⟨h1, h2⟩ := ih (pv ++ [!originEff mp mi ri pv ce src], ce ++ [originEff mp mi ri pv ce src])
      exact ⟨fun k hk => by rw [h1 k (by simp; omega), List.getElem?_append_left hk],
             fun k hk => by rw [h2 k (by simp; omega), List.getElem?_append_left hk]⟩
    | nor s0 s1 =>
      simp only [List.foldl_cons, evalGateStep]
      obtain ⟨h1, h2⟩ := ih (pv ++ [!((originEff mp mi ri pv ce s0) || (originEff mp mi ri pv ce s1))], ce ++ [false])
      exact ⟨fun k hk => by rw [h1 k (by simp; omega), List.getElem?_append_left hk],
             fun k hk => by rw [h2 k (by simp; omega), List.getElem?_append_left hk]⟩

theorem evalGates_append_prefix (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (gs1 gs2 : List GateSpec) :
    (∀ k < gs1.length, (evalGates mp mi ri (gs1 ++ gs2)).1[k]? = (evalGates mp mi ri gs1).1[k]?) ∧
    (∀ k < gs1.length, (evalGates mp mi ri (gs1 ++ gs2)).2[k]? = (evalGates mp mi ri gs1).2[k]?) := by
  rw [evalGates_foldl_eq, evalGates_foldl_eq, List.foldl_append]
  have ⟨hl1, hl2⟩ := foldl_evalGateStep_len mp mi ri gs1 ([], [])
  simp only [List.length_nil, Nat.zero_add] at hl1 hl2
  obtain ⟨h1, h2⟩ := foldl_evalGateStep_prefix mp mi ri gs2 (gs1.foldl (evalGateStep mp mi ri) ([], []))
  exact ⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩

theorem originEff_append (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (gs1 gs2 : List GateSpec) {o : Origin} (ho : originLt gs1.length o) :
    originEff mp mi ri (evalGates mp mi ri (gs1 ++ gs2)).1 (evalGates mp mi ri (gs1 ++ gs2)).2 o =
    originEff mp mi ri (evalGates mp mi ri gs1).1 (evalGates mp mi ri gs1).2 o := by
  obtain ⟨h1, h2⟩ := evalGates_append_prefix mp mi ri gs1 gs2
  cases o with
  | mem _ => rfl
  | report _ _ => rfl
  | gateProbe g => simp only [originEff, h1 g ho]
  | gateCont g => simp only [originEff, h2 g ho]

private theorem evalGates_snoc (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (gs : List GateSpec) (spec : GateSpec) :
    evalGates mp mi ri (gs ++ [spec]) = evalGateStep mp mi ri (evalGates mp mi ri gs) spec := by
  rw [evalGates_foldl_eq, evalGates_foldl_eq, List.foldl_append]; rfl

private theorem originLt_mono {a b : ℕ} (hab : a ≤ b) {o : Origin} (ho : originLt a o) :
    originLt b o := by
  cases o with
  | mem _ => trivial
  | report _ _ => trivial
  | gateProbe g => exact Nat.lt_of_lt_of_le ho hab
  | gateCont g => exact Nat.lt_of_lt_of_le ho hab

private theorem not_mem_of_originLt {l : List Origin} {bound : ℕ}
    (hl : ∀ o ∈ l, originLt bound o) :
    ∀ g ≥ bound, Origin.gateProbe g ∉ l ∧ Origin.gateCont g ∉ l := by
  intro g hg
  constructor
  · intro hm; have := hl _ hm; simp [originLt] at this; omega
  · intro hm; have := hl _ hm; simp [originLt] at this; omega

/-- Helper: replacing element at `w < cur.length` with a fresh `x` and moving the old
element `cur[w]` into `consumed` preserves `Nodup`. -/
private theorem nodup_move_replace {α : Type} {consumed cur : List α} {w : ℕ} {x : α}
    (hw : w < cur.length)
    (hnd : (consumed ++ cur).Nodup)
    (hx_c : x ∉ consumed) (hx_cur : x ∉ cur) :
    ((consumed ++ [cur[w]]) ++ cur.set w x).Nodup := by
  have h1 := List.nodup_append.mp hnd
  have hcur_nd : cur.Nodup := h1.2.1
  have hcons_nd : consumed.Nodup := h1.1
  have hdisj := h1.2.2
  have hcw_not_cons : cur[w] ∉ consumed := fun hm =>
    hdisj cur[w] hm cur[w] (List.getElem_mem hw) rfl
  have hset_sub : ∀ y ∈ cur.set w x, y = x ∨ (y ∈ cur ∧ y ≠ cur[w]) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_set] at hj
    by_cases hjw : j = w
    · subst hjw; left; simp
    · right
      rw [List.getElem_set_ne (Ne.symm hjw)]
      refine ⟨List.getElem_mem hj, fun heq => hjw ?_⟩
      exact (List.Nodup.getElem_inj_iff hcur_nd).mp heq
  have hset_nd : (cur.set w x).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    rw [List.length_set] at hi hj
    simp only [Fin.mk.injEq]
    by_cases hiw : i = w <;> by_cases hjw : j = w
    · omega
    · subst hiw
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hjw)] at heq
      have hj' : j < cur.length := by simpa using hj
      exact absurd (heq ▸ List.getElem_mem hj') hx_cur
    · subst hjw
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hiw)] at heq
      have hi' : i < cur.length := by simpa using hi
      exact absurd (heq.symm ▸ List.getElem_mem hi') hx_cur
    · simp only [List.getElem_set_ne (Ne.symm hiw), List.getElem_set_ne (Ne.symm hjw)] at heq
      exact (List.Nodup.getElem_inj_iff hcur_nd).mp heq
  rw [List.nodup_append]
  refine ⟨List.nodup_append.mpr ⟨hcons_nd, List.nodup_singleton _, fun a ha b hb => by
    rw [List.mem_singleton.mp hb]; intro heq; subst heq; exact hcw_not_cons ha⟩, hset_nd, ?_⟩
  intro a ha b hb hab
  subst hab
  rcases hset_sub a hb with rfl | ⟨ha_cur, ha_ne⟩
  · rcases List.mem_append.mp ha with h | h
    · exact hx_c h
    · exact hx_cur (List.mem_singleton.mp h ▸ List.getElem_mem hw)
  · rcases List.mem_append.mp ha with h | h
    · exact hdisj a h a ha_cur rfl
    · exact ha_ne (List.mem_singleton.mp h)

/-- Structural + semantic invariant maintained throughout `lowerSLP`. -/
private structure LInv (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (nMem nRegs : ℕ) (vals : List Bool) (gs : List GateSpec) (outs : List Origin)
    (cur : List Origin) : Prop where
  curLen : cur.length = vals.length
  acyclic : ∀ g (hg : g < gs.length), ∀ o ∈ gateInputs gs[g], originLt g o
  norProbe : ∀ g (hg : g < gs.length), match gs[g] with
    | .nor s0 s1 => ∃ g0 g1, s0 = .gateProbe g0 ∧ s1 = .gateProbe g1
    | _ => True
  outsLt : ∀ o ∈ outs, originLt gs.length o
  curLt : ∀ o ∈ cur, originLt gs.length o
  nodup : ((gs.flatMap gateInputs ++ outs) ++ cur).Nodup
  memPrefix : ∀ i < nMem, i < gs.length ∧ gs[i]? = some (.unary (.mem i))
  repPrefix : ∀ k < 2 * nRegs, nMem + k < gs.length ∧
    gs[nMem + k]? = some (.unary (.report (k / 2) (k % 2 == 1)))
  sem : ∀ w < vals.length,
    originEff mp mi ri (evalGates mp mi ri gs).1 (evalGates mp mi ri gs).2
      (cur[w]?.getD (.mem 0)) = vals[w]?.getD false

private theorem all_inputs_lt {gs : List GateSpec}
    (h : ∀ g (hg : g < gs.length), ∀ o ∈ gateInputs gs[g], originLt g o) :
    ∀ o ∈ gs.flatMap gateInputs, originLt gs.length o := by
  intro o ho
  obtain ⟨spec, hspec, hos⟩ := List.mem_flatMap.mp ho
  obtain ⟨g, hg, rfl⟩ := List.mem_iff_getElem.mp hspec
  exact originLt_mono (Nat.le_of_lt hg) (h g hg o hos)

private theorem tapWire_preserves {mp : Bool} {mi : ℕ → Bool} {ri : ℕ → Bool → Bool}
    {nMem nRegs : ℕ} {vals : List Bool} {gs : List GateSpec} {outs cur : List Origin}
    (h : LInv mp mi ri nMem nRegs vals gs outs cur) {w : ℕ} (hw : w < vals.length) :
    let r := tapWire gs cur w
    r.2.2 = gs.length + 1 ∧
    LInv mp mi ri nMem nRegs vals r.1 (outs ++ [.gateProbe r.2.2]) r.2.1 ∧
    (evalGates mp mi ri r.1).1[r.2.2]? = some (vals[w]?.getD false) := by
  have hwCur : w < cur.length := by rw [h.curLen]; exact hw
  set o := cur[w] with hoEq
  have ho_get : cur[w]?.getD (.mem 0) = o := by simp [List.getElem?_eq_getElem hwCur, hoEq]
  set g1 := gs.length with hg1
  set g2 := g1 + 1 with hg2
  set gs1 := gs ++ [.unary o] with hgs1
  set gs2 := gs ++ [.unary o, .unary (.gateProbe g1)] with hgs2
  have hgs2_eq : gs2 = gs1 ++ [.unary (.gateProbe g1)] := by simp [hgs1, hgs2]
  have hgs2_len : gs2.length = g1 + 2 := by simp [hgs2, hg1]
  have hoLt : originLt g1 o := h.curLt o (List.getElem_mem hwCur)
  -- Semantic calculation
  have hv_o : originEff mp mi ri (evalGates mp mi ri gs).1 (evalGates mp mi ri gs).2 o =
      vals[w]?.getD false := by
    rw [← ho_get]; exact h.sem w hw
  have hlen_pv : (evalGates mp mi ri gs).1.length = g1 := (evalGates_len mp mi ri gs).1
  have hlen_ce : (evalGates mp mi ri gs).2.length = g1 := (evalGates_len mp mi ri gs).2
  have hev1 : evalGates mp mi ri gs1 =
      ((evalGates mp mi ri gs).1 ++ [!(vals[w]?.getD false)],
       (evalGates mp mi ri gs).2 ++ [vals[w]?.getD false]) := by
    rw [hgs1, evalGates_snoc, evalGateStep, hv_o]
  have hpv1_g1 : (evalGates mp mi ri gs1).1[g1]? = some (!(vals[w]?.getD false)) := by
    rw [hev1, List.getElem?_append_right (by omega), hlen_pv, Nat.sub_self]; rfl
  have hce1_g1 : (evalGates mp mi ri gs1).2[g1]? = some (vals[w]?.getD false) := by
    rw [hev1, List.getElem?_append_right (by omega), hlen_ce, Nat.sub_self]; rfl
  have hev2 : evalGates mp mi ri gs2 =
      ((evalGates mp mi ri gs1).1 ++ [vals[w]?.getD false],
       (evalGates mp mi ri gs1).2 ++ [!(vals[w]?.getD false)]) := by
    rw [hgs2_eq, evalGates_snoc, evalGateStep]
    simp only [originEff, hpv1_g1, Option.getD_some, Bool.not_not]
  have hpv2_g2 : (evalGates mp mi ri gs2).1[g2]? = some (vals[w]?.getD false) := by
    rw [hev2, List.getElem?_append_right (by rw [(evalGates_len mp mi ri gs1).1, hgs1]; simp [hg1, hg2]),
      (evalGates_len mp mi ri gs1).1, hgs1]
    simp [hg1, hg2]
  have hce2_g1 : (evalGates mp mi ri gs2).2[g1]? = some (vals[w]?.getD false) := by
    rw [hev2, List.getElem?_append_left (by rw [(evalGates_len mp mi ri gs1).2, hgs1]; simp [hg1])]
    exact hce1_g1
  -- Freshness of g1, g2 relative to old origins
  have hold_lt : ∀ x ∈ (gs.flatMap gateInputs ++ outs) ++ cur, originLt g1 x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact all_inputs_lt h.acyclic x h1a
      · exact h.outsLt x h1b
    · exact h.curLt x h2
  have hfresh1 := not_mem_of_originLt hold_lt g1 (le_refl g1)
  have hfresh2 := not_mem_of_originLt hold_lt g2 (by omega)
  have hnd_step1 : ((gs.flatMap gateInputs ++ outs ++ [o]) ++ cur.set w (.gateCont g1)).Nodup := by
    apply nodup_move_replace hwCur h.nodup
    · intro hm; exact hfresh1.2 (List.mem_append_left _ hm)
    · intro hm; exact hfresh1.2 (List.mem_append_right _ hm)
  have hnd_final : ((gs2.flatMap gateInputs ++ (outs ++ [Origin.gateProbe g2])) ++
      cur.set w (Origin.gateCont g1)).Nodup := by
    have hflat : gs2.flatMap gateInputs = gs.flatMap gateInputs ++ [o, Origin.gateProbe g1] := by
      simp [hgs2, gateInputs]
    rw [hflat]
    -- Rearrange as a permutation of `((gs.flatMap gateInputs ++ outs ++ [o]) ++ cur.set w (.gateCont g1)) ++ [.gateProbe g1, .gateProbe g2]`.
    have hperm : ((gs.flatMap gateInputs ++ [o, Origin.gateProbe g1] ++ (outs ++ [Origin.gateProbe g2])) ++
        cur.set w (Origin.gateCont g1)).Perm
        (((gs.flatMap gateInputs ++ outs ++ [o]) ++ cur.set w (Origin.gateCont g1)) ++
          [Origin.gateProbe g1, Origin.gateProbe g2]) := by
      simp only [List.append_assoc]
      have p1 : ([o, Origin.gateProbe g1] ++ (outs ++ [Origin.gateProbe g2] ++ cur.set w (Origin.gateCont g1))).Perm
          (outs ++ [o] ++ cur.set w (Origin.gateCont g1) ++ [Origin.gateProbe g1, Origin.gateProbe g2]) := by
        have pa : ([o, Origin.gateProbe g1] ++ (outs ++ [Origin.gateProbe g2] ++ cur.set w (Origin.gateCont g1))).Perm
            (outs ++ [o] ++ ([Origin.gateProbe g1, Origin.gateProbe g2] ++ cur.set w (Origin.gateCont g1))) := by
          have := List.perm_append_comm (l₁ := [o, Origin.gateProbe g1]) (l₂ := outs)
          simpa [List.append_assoc] using this.append_right ([Origin.gateProbe g2] ++ cur.set w (Origin.gateCont g1))
        have pb : (outs ++ [o] ++ ([Origin.gateProbe g1, Origin.gateProbe g2] ++ cur.set w (Origin.gateCont g1))).Perm
            (outs ++ [o] ++ cur.set w (Origin.gateCont g1) ++ [Origin.gateProbe g1, Origin.gateProbe g2]) := by
          have := List.perm_append_comm (l₁ := [Origin.gateProbe g1, Origin.gateProbe g2])
            (l₂ := cur.set w (Origin.gateCont g1))
          simpa [List.append_assoc] using this.append_left (outs ++ [o])
        exact pa.trans pb
      simpa [List.append_assoc] using p1.append_left (gs.flatMap gateInputs)
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hnd_step1, by simp [hg2], ?_⟩
    intro a ha b hb hab
    subst hab
    have ha_not_new : a ≠ .gateProbe g1 ∧ a ≠ .gateProbe g2 := by
      have ha' : a ∈ (gs.flatMap gateInputs ++ outs) ++ cur ∨ a = .gateCont g1 := by
        rcases List.mem_append.mp ha with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · exact Or.inl (List.mem_append_left _ h1a)
          · rw [List.mem_singleton.mp h1b]
            exact Or.inl (List.mem_append_right _ (List.getElem_mem hwCur))
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
          rw [List.length_set] at hj
          by_cases hjw : j = w
          · subst hjw; exact Or.inr (by simp)
          · rw [List.getElem_set_ne (Ne.symm hjw)]
            exact Or.inl (List.mem_append_right _ (List.getElem_mem hj))
      rcases ha' with hmem | rfl
      · exact ⟨fun h => hfresh1.1 (h ▸ hmem), fun h => hfresh2.1 (h ▸ hmem)⟩
      · exact ⟨by simp, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ha_not_new.1 rfl
    · exact ha_not_new.2 rfl
  have htap1 : (tapWire gs cur w).1 = gs2 := by simp [tapWire, ho_get, hgs2, hg1]
  refine ⟨rfl, ?_, ?_⟩
  · refine
      { curLen := by simp [tapWire, h.curLen]
        acyclic := fun g hg x hx => by
          have hg' : g < gs2.length := htap1 ▸ hg
          have hEqAll : (tapWire gs cur w).1[g] = gs2[g] := Option.some.inj (by
            rw [← List.getElem?_eq_getElem hg, ← List.getElem?_eq_getElem hg', htap1])
          rw [hEqAll] at hx
          have hget_lt : ∀ (hlt : g < g1), gs2[g]? = some gs[g] := fun hlt => by
            rw [hgs2, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
          by_cases hlt : g < g1
          · have hEq : gs2[g] = gs[g] := Option.some.inj (by rw [← List.getElem?_eq_getElem hg', hget_lt hlt])
            rw [hEq] at hx; exact h.acyclic g hlt x hx
          by_cases heq1 : g = g1
          · have hEq : gs2[g] = .unary o := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hg', heq1, hgs2, List.getElem?_append_right (le_refl _),
                hg1, Nat.sub_self]; rfl)
            rw [hEq] at hx; simp only [gateInputs, List.mem_singleton] at hx
            subst hx; rw [heq1]; exact hoLt
          · have heq2 : g = g2 := by simp [tapWire] at hg; omega
            have hEq : gs2[g] = .unary (.gateProbe g1) := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hg', heq2, hgs2, List.getElem?_append_right (by omega : gs.length ≤ g2),
                show g2 - gs.length = 1 by omega]; rfl)
            rw [hEq] at hx; simp only [gateInputs, List.mem_singleton] at hx
            subst hx; rw [heq2]; simp [originLt, hg2]
        norProbe := fun g hg => by
          have hg' : g < gs2.length := htap1 ▸ hg
          have hEqAll : (tapWire gs cur w).1[g] = gs2[g] := Option.some.inj (by
            rw [← List.getElem?_eq_getElem hg, ← List.getElem?_eq_getElem hg', htap1])
          rw [hEqAll]
          by_cases hlt : g < g1
          · have hEq : gs2[g] = gs[g] := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hg', hgs2, List.getElem?_append_left hlt,
                List.getElem?_eq_getElem hlt])
            rw [hEq]; exact h.norProbe g hlt
          by_cases heq1 : g = g1
          · have hEq : gs2[g] = .unary o := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hg', heq1, hgs2, List.getElem?_append_right (le_refl _),
                hg1, Nat.sub_self]; rfl)
            rw [hEq]; trivial
          · have heq2 : g = g2 := by simp [tapWire] at hg; omega
            have hEq : gs2[g] = .unary (.gateProbe g1) := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hg', heq2, hgs2, List.getElem?_append_right (by omega : gs.length ≤ g2),
                show g2 - gs.length = 1 by omega]; rfl)
            rw [hEq]; trivial
        outsLt := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact originLt_mono (by simp [tapWire]) (h.outsLt x h1)
          · rw [List.mem_singleton.mp h2]; simp [tapWire, originLt]
        curLt := fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          have hj' : j < cur.length := by simpa [tapWire] using hj
          by_cases hjw : j = w
          · subst hjw; simp [tapWire, hwCur, originLt]
          · have : (tapWire gs cur w).2.1[j] = cur[j] := by
              simp [tapWire, List.getElem_set_ne (Ne.symm hjw)]
            rw [this]
            exact originLt_mono (by simp [tapWire]) (h.curLt _ (List.getElem_mem hj'))
        nodup := by simpa [tapWire, ho_get, hgs2, hg1, hg2] using hnd_final
        memPrefix := fun i hi => by
          obtain ⟨hlt, hget⟩ := h.memPrefix i hi
          exact ⟨by simp [tapWire]; omega, by simp [tapWire, List.getElem?_append_left hlt, hget]⟩
        repPrefix := fun k hk => by
          obtain ⟨hlt, hget⟩ := h.repPrefix k hk
          exact ⟨by simp [tapWire]; omega, by simp [tapWire, List.getElem?_append_left hlt, hget]⟩
        sem := fun j hj => by
          have hjCur : j < cur.length := by rw [h.curLen]; exact hj
          by_cases hjw : j = w
          · subst hjw
            simp only [tapWire, ho_get, List.getElem?_set_self hjCur, Option.getD_some, originEff]
            rw [show gs ++ [.unary o, .unary (.gateProbe gs.length)] = gs2 from rfl, hce2_g1]
            rfl
          · simp only [tapWire, ho_get, List.getElem?_set_ne (Ne.symm hjw)]
            rw [show gs ++ [.unary o, .unary (.gateProbe gs.length)] = gs2 from rfl, hgs2,
              originEff_append mp mi ri gs [.unary o, .unary (.gateProbe g1)]
                (by rw [List.getElem?_eq_getElem hjCur]; exact h.curLt _ (List.getElem_mem hjCur))]
            exact h.sem j hj }
  · simpa [tapWire, ho_get, hgs2, hg1, hg2] using hpv2_g2

private theorem lowerStep_preserves {mp : Bool} {mi : ℕ → Bool} {ri : ℕ → Bool → Bool}
    {nMem nRegs : ℕ} {vals : List Bool} {gs : List GateSpec} {cur : List Origin}
    (h : LInv mp mi ri nMem nRegs vals gs [] cur) {op : BOp} (hop : opWF vals.length op) :
    let r := lowerStep gs cur op
    LInv mp mi ri nMem nRegs (vals ++ [evalOp vals op]) r.1 [] r.2 := by
  -- Helper: append one fresh gate consuming `outs` (now empty!) and push `.gateProbe g` to `cur`.
  have pushGate (gs0 : List GateSpec) (outs0 cur0 : List Origin) (spec : GateSpec)
      (h0 : LInv mp mi ri nMem nRegs vals gs0 outs0 cur0)
      (hcons : gateInputs spec = outs0)
      (hnor : match spec with | .nor s0 s1 => ∃ g0 g1, s0 = .gateProbe g0 ∧ s1 = .gateProbe g1 | _ => True)
      (hval : (evalGates mp mi ri (gs0 ++ [spec])).1[gs0.length]? = some (evalOp vals op)) :
      LInv mp mi ri nMem nRegs (vals ++ [evalOp vals op]) (gs0 ++ [spec]) []
        (cur0 ++ [.gateProbe gs0.length]) := by
    set g := gs0.length
    have hfresh : Origin.gateProbe g ∉ (gs0.flatMap gateInputs ++ outs0) ++ cur0 := by
      refine (not_mem_of_originLt (fun x hx => ?_) g (le_refl g)).1
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact all_inputs_lt h0.acyclic x h1a
        · exact h0.outsLt x h1b
      · exact h0.curLt x h2
    refine
      { curLen := by simp [h0.curLen]
        acyclic := fun k hk x hx => by
          by_cases hlt : k < g
          · rw [List.getElem_append_left hlt] at hx
            exact h0.acyclic k hlt x hx
          · have heq : k = g := by simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
            rw [List.getElem_append_right (by omega : gs0.length ≤ k)] at hx
            have h0s : k - gs0.length = 0 := by omega
            simp only [h0s, List.getElem_cons_zero, hcons] at hx
            rw [heq]; exact h0.outsLt x hx
        norProbe := fun k hk => by
          by_cases hlt : k < g
          · rw [List.getElem_append_left hlt]; exact h0.norProbe k hlt
          · have heq : k = g := by simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega
            have hEq : (gs0 ++ [spec])[k] = spec := Option.some.inj (by
              rw [← List.getElem?_eq_getElem hk, List.getElem?_append_right (by omega : gs0.length ≤ k),
                show k - gs0.length = 0 by omega]; rfl)
            rw [hEq]
            cases spec <;> exact hnor
        outsLt := fun _ hx => by simp at hx
        curLt := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact originLt_mono (by simp) (h0.curLt x h1)
          · rw [List.mem_singleton.mp h2]; simp [originLt, g]
        nodup := by
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hcons]
          rw [← List.append_assoc, List.nodup_append]
          exact ⟨h0.nodup, List.nodup_singleton _, fun a ha b hb hab => by
            rw [List.mem_singleton.mp hb] at hab; subst hab; exact hfresh ha⟩
        memPrefix := fun i hi => by
          obtain ⟨hlt, hget⟩ := h0.memPrefix i hi
          exact ⟨by simp; omega, by rw [List.getElem?_append_left hlt]; exact hget⟩
        repPrefix := fun k hk => by
          obtain ⟨hlt, hget⟩ := h0.repPrefix k hk
          exact ⟨by simp; omega, by rw [List.getElem?_append_left hlt]; exact hget⟩
        sem := fun j hj => by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj
          by_cases hlt : j < vals.length
          · have hjCur : j < cur0.length := by rw [h0.curLen]; exact hlt
            rw [List.getElem?_append_left hjCur, List.getElem?_append_left hlt,
              originEff_append mp mi ri gs0 [spec]
                (by rw [List.getElem?_eq_getElem hjCur]; exact h0.curLt _ (List.getElem_mem hjCur))]
            exact h0.sem j hlt
          · have heq : j = vals.length := by omega
            subst heq
            have hlenEq : cur0.length = vals.length := h0.curLen
            rw [List.getElem?_append_right (by omega : cur0.length ≤ vals.length),
              List.getElem?_append_right (le_refl vals.length),
              show vals.length - cur0.length = 0 by omega, Nat.sub_self]
            simp only [List.getElem?_cons_zero, Option.getD_some, originEff, hval] }
  cases op with
  | const1 =>
    refine pushGate gs [] cur .const1 h rfl trivial ?_
    rw [evalGates_snoc, evalGateStep, List.getElem?_append_right (by rw [(evalGates_len mp mi ri gs).1]),
      (evalGates_len mp mi ri gs).1, Nat.sub_self]
    rfl
  | not w =>
    have hw : w < vals.length := hop
    obtain ⟨_, h1, hv1⟩ := tapWire_preserves h hw
    set r1 := tapWire gs cur w
    refine pushGate r1.1 [.gateProbe r1.2.2] r1.2.1 (.unary (.gateProbe r1.2.2)) h1 rfl trivial ?_
    rw [evalGates_snoc, evalGateStep, List.getElem?_append_right (by rw [(evalGates_len mp mi ri r1.1).1]),
      (evalGates_len mp mi ri r1.1).1, Nat.sub_self]
    simp [originEff, hv1, evalOp]
  | nor w0 w1 =>
    obtain ⟨hw0, hw1⟩ := hop
    obtain ⟨hg0, h1, hv0⟩ := tapWire_preserves h hw0
    set r1 := tapWire gs cur w0
    obtain ⟨hg1, h2, hv1⟩ := tapWire_preserves h1 hw1
    set r2 := tapWire r1.1 r1.2.1 w1
    have hv0' : (evalGates mp mi ri r2.1).1[r1.2.2]? = some (vals[w0]?.getD false) := by
      have hsub : r2.1 = r1.1 ++ [.unary (r1.2.1[w1]?.getD (.mem 0)), .unary (.gateProbe r1.1.length)] := rfl
      rw [hsub, (evalGates_append_prefix mp mi ri r1.1 _).1 r1.2.2 (by simp [r1, tapWire])]
      exact hv0
    refine pushGate r2.1 [.gateProbe r1.2.2, .gateProbe r2.2.2] r2.2.1
      (.nor (.gateProbe r1.2.2) (.gateProbe r2.2.2)) h2 rfl ⟨r1.2.2, r2.2.2, rfl, rfl⟩ ?_
    rw [evalGates_snoc, evalGateStep, List.getElem?_append_right (by rw [(evalGates_len mp mi ri r2.1).1]),
      (evalGates_len mp mi ri r2.1).1, Nat.sub_self]
    simp [originEff, hv0', hv1, evalOp]

private theorem init_LInv (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool) (nMem nRegs : ℕ) :
    let nIn := nMem + 2 * nRegs
    let gMem := (List.range nMem).map fun i => GateSpec.unary (.mem i)
    let gRep := (List.range (2 * nRegs)).map fun k =>
      GateSpec.unary (.report (k / 2) (k % 2 == 1))
    let gMemPos := (List.range nMem).map fun i => GateSpec.unary (.gateProbe i)
    let gs0 := gMem ++ gRep ++ gMemPos
    let cur0 : List Origin :=
      (List.range nMem).map (fun i => Origin.gateProbe (nIn + i)) ++
      (List.range (2 * nRegs)).map (fun k => Origin.gateProbe (nMem + k))
    LInv mp mi ri nMem nRegs (slpInitVals nMem nRegs (fun i => mp && mi i) ri) gs0 [] cur0 := by
  intro nIn gMem gRep gMemPos gs0 cur0
  have hlen_gMem : gMem.length = nMem := by simp [gMem]
  have hlen_gRep : gRep.length = 2 * nRegs := by simp [gRep]
  have hlen_gMemPos : gMemPos.length = nMem := by simp [gMemPos]
  have hlen_gs0 : gs0.length = nIn + nMem := by simp [gs0, nIn, hlen_gMem, hlen_gRep, hlen_gMemPos]; omega
  -- Helper: evaluate the three blocks of `gs0`
  have hev_gMem : ∀ m, (evalGates mp mi ri ((List.range m).map fun i => GateSpec.unary (.mem i))).1 =
      (List.range m).map (fun i => !(mp && mi i)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, evalGates_snoc, evalGateStep,
        List.map_append, List.map_singleton, ih]
      rfl
  have hev_gRep : ∀ m acc,
      (((List.range m).map fun k => GateSpec.unary (.report (k / 2) (k % 2 == 1))).foldl
        (evalGateStep mp mi ri) acc).1 =
      acc.1 ++ (List.range m).map (fun k => ri (k / 2) (k % 2 == 1)) := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, evalGateStep, ih acc]
      simp [originEff, List.append_assoc]
  have hev_gMemPos : ∀ m acc, (∀ i < m, acc.1[i]? = some (!(mp && mi i))) →
      (((List.range m).map fun i => GateSpec.unary (.gateProbe i)).foldl
        (evalGateStep mp mi ri) acc).1 =
      acc.1 ++ (List.range m).map (fun i => mp && mi i) := by
    intro m
    induction m with
    | zero => intro acc _; simp
    | succ m ih =>
      intro acc hacc
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, evalGateStep]
      have hprev := ih acc (fun i hi => hacc i (by omega))
      rw [hprev]
      have hget : (acc.1 ++ (List.range m).map (fun i => mp && mi i))[m]? = some (!(mp && mi m)) := by
        have hm_lt : m < acc.1.length := by
          cases h : acc.1[m]? with
          | none => have := hacc m (by omega); simp [h] at this
          | some _ =>
            by_contra hge
            rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at h
            cases h
        rw [List.getElem?_append_left hm_lt]
        exact hacc m (by omega)
      simp [originEff, hget, List.append_assoc]
  have hpv_gs0 : (evalGates mp mi ri gs0).1 =
      (List.range nMem).map (fun i => !(mp && mi i)) ++
      (List.range (2 * nRegs)).map (fun k => ri (k / 2) (k % 2 == 1)) ++
      (List.range nMem).map (fun i => mp && mi i) := by
    rw [show gs0 = (gMem ++ gRep) ++ gMemPos from rfl, evalGates_foldl_eq,
      List.foldl_append, List.foldl_append]
    have h1 : (gMem.foldl (evalGateStep mp mi ri) ([], [])).1 =
        (List.range nMem).map (fun i => !(mp && mi i)) := by
      rw [← evalGates_foldl_eq]; exact hev_gMem nMem
    have h2 : ((gMem ++ gRep).foldl (evalGateStep mp mi ri) ([], [])).1 =
        (List.range nMem).map (fun i => !(mp && mi i)) ++
        (List.range (2 * nRegs)).map (fun k => ri (k / 2) (k % 2 == 1)) := by
      rw [List.foldl_append, hev_gRep, h1]
    have hacc : ∀ i < nMem,
        (gRep.foldl (evalGateStep mp mi ri) (gMem.foldl (evalGateStep mp mi ri) ([], []))).1[i]? =
        some (!(mp && mi i)) := by
      intro i hi
      rw [← List.foldl_append, h2, List.getElem?_append_left (by simp [hi])]
      simp [hi]
    rw [hev_gMemPos nMem _ hacc, ← List.foldl_append, h2]
  -- Flatmap of inputs of `gs0`
  have hflat : gs0.flatMap gateInputs =
      (List.range nMem).map Origin.mem ++
      (List.range (2 * nRegs)).map (fun k => Origin.report (k / 2) (k % 2 == 1)) ++
      (List.range nMem).map Origin.gateProbe := by
    have hfm : ∀ {α β : Type} (f : α → β) (l : List α),
        l.flatMap (fun a => [f a]) = l.map f := fun f l => by
      induction l with | nil => rfl | cons x xs ih => simp [ih]
    simp [gs0, gMem, gRep, gMemPos, List.flatMap_map, gateInputs, hfm]
  have hnd_all : ((gs0.flatMap gateInputs ++ []) ++ cur0).Nodup := by
    rw [List.append_nil, hflat]
    -- All 5 pieces are pairwise disjoint and each is Nodup!
    have nd1 : ((List.range nMem).map Origin.mem).Nodup :=
      List.Nodup.map (fun _ _ h => by cases h; rfl) List.nodup_range
    have nd2 : ((List.range (2 * nRegs)).map fun k => Origin.report (k / 2) (k % 2 == 1)).Nodup :=
      List.Nodup.map (fun a b h => by
        injection h with hq hr
        have hmod : a % 2 = b % 2 := by
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at hr <;> omega
        omega) List.nodup_range
    have nd3 : ((List.range nMem).map Origin.gateProbe).Nodup :=
      List.Nodup.map (fun _ _ h => by injection h) List.nodup_range
    have nd4 : ((List.range nMem).map fun i => Origin.gateProbe (nIn + i)).Nodup :=
      List.Nodup.map (fun a b h => by injection h with h'; omega) List.nodup_range
    have nd5 : ((List.range (2 * nRegs)).map fun k => Origin.gateProbe (nMem + k)).Nodup :=
      List.Nodup.map (fun a b h => by injection h with h'; omega) List.nodup_range
    simp only [cur0, List.append_assoc]
    rw [List.nodup_append]; refine ⟨nd1, ?_, by
      intro a ha b hb h; subst h
      simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h⟩
    rw [List.nodup_append]; refine ⟨nd2, ?_, by
      intro a ha b hb h; subst h
      simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h⟩
    rw [List.nodup_append]; refine ⟨nd3, ?_, by
      intro a ha b hb h; subst h
      simp only [List.mem_map, List.mem_range, List.mem_append] at ha hb
      rcases ha with ⟨i, hi, rfl⟩
      rcases hb with ⟨j, hj, heq⟩ | ⟨k, hk, heq⟩ <;> injection heq with h' <;> omega⟩
    rw [List.nodup_append]; refine ⟨nd4, nd5, by
      intro a ha b hb h; subst h
      simp only [List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨i, hi, rfl⟩
      rcases hb with ⟨k, hk, heq⟩
      injection heq with h'; omega⟩
  have hgs0_get : ∀ g (hg : g < gs0.length),
      gs0[g] = if g < nMem then .unary (.mem g)
        else if g < nIn then .unary (.report ((g - nMem) / 2) ((g - nMem) % 2 == 1))
        else .unary (.gateProbe (g - nIn)) := by
    intro g hg
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hg]
    by_cases h1 : g < nMem
    · rw [if_pos h1, show gs0 = (gMem ++ gRep) ++ gMemPos from rfl,
        List.getElem?_append_left (by simp [gMem, gRep]; omega),
        List.getElem?_append_left (by simp [gMem]; omega)]
      simp [gMem, h1]
    by_cases h2 : g < nIn
    · rw [if_neg h1, if_pos h2, show gs0 = (gMem ++ gRep) ++ gMemPos from rfl,
        List.getElem?_append_left (by simp [gMem, gRep]; omega),
        List.getElem?_append_right (by simp [gMem]; omega)]
      simp [gMem, gRep, show g - nMem < 2 * nRegs by omega]
    · rw [if_neg h1, if_neg h2, show gs0 = (gMem ++ gRep) ++ gMemPos from rfl,
        List.getElem?_append_right (by simp [gMem, gRep]; omega)]
      simp [gMem, gRep, gMemPos, nIn, show g - (nMem + 2 * nRegs) < nMem by omega]
  refine
    { curLen := by simp [cur0, slpInitVals]
      acyclic := fun g hg o ho => by
        rw [hgs0_get g hg] at ho
        by_cases h1 : g < nMem
        · rw [if_pos h1] at ho; simp only [gateInputs, List.mem_singleton] at ho; subst ho; trivial
        by_cases h2 : g < nIn
        · rw [if_neg h1, if_pos h2] at ho; simp only [gateInputs, List.mem_singleton] at ho; subst ho; trivial
        · rw [if_neg h1, if_neg h2] at ho; simp only [gateInputs, List.mem_singleton] at ho; subst ho
          simp only [originLt]; omega
      norProbe := fun g hg => by
        rw [hgs0_get g hg]
        by_cases h1 : g < nMem
        · rw [if_pos h1]; trivial
        by_cases h2 : g < nIn
        · rw [if_neg h1, if_pos h2]; trivial
        · rw [if_neg h1, if_neg h2]; trivial
      outsLt := fun _ h => by simp at h
      curLt := fun o ho => by
        simp only [cur0, List.mem_append, List.mem_map, List.mem_range] at ho
        rcases ho with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ <;> simp only [originLt] <;> omega
      nodup := hnd_all
      memPrefix := fun i hi => ⟨by omega, by
        have hlt : i < gs0.length := by omega
        rw [List.getElem?_eq_getElem hlt, hgs0_get i hlt, if_pos hi]⟩
      repPrefix := fun k hk => ⟨by omega, by
        have hlt : nMem + k < gs0.length := by omega
        rw [List.getElem?_eq_getElem hlt, hgs0_get (nMem + k) hlt,
          if_neg (by omega), if_pos (by omega)]
        simp only [Nat.add_sub_cancel_left]⟩
      sem := fun w hw => by
        rw [slpInitVals_length] at hw
        by_cases hw1 : w < nMem
        · rw [slpInitVals_mem _ _ _ _ hw1]
          have hcur : cur0[w]? = some (.gateProbe (nIn + w)) := by
            rw [List.getElem?_append_left (by simp [hw1])]; simp [hw1]
          rw [hcur]; simp only [Option.getD_some, originEff, hpv_gs0]
          rw [List.getElem?_append_right (by simp [nIn])]
          simp [nIn, hw1]
        · have hk : w - nMem < 2 * nRegs := by omega
          have hcur : cur0[w]? = some (.gateProbe w) := by
            rw [List.getElem?_append_right (by simp; omega)]
            simp [hk, show nMem + (w - nMem) = w by omega]
          rw [hcur]; simp only [Option.getD_some, originEff, hpv_gs0]
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range, List.getElem?_map,
            List.getElem?_range hk, Option.map_some, Option.getD_some]
          rw [slpInitVals, List.getElem?_append_right (by simp; omega)]
          simp [hk] }

/-- Main theorem of `LowerCorrect`: lowering any well-formed `SLP` yields a
well-formed, acyclic, linear-use `GateCircuit` with exact Boolean equivalence
under both `mp = false` (Frame 0 empty start) and `mp = true` (frames `≥ 1`). -/
theorem lowerSLP_correct (S : SLP) (hS : S.WF) (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool) :
    let C := lowerSLP S
    let vals := evalOps (slpInitVals S.nMem S.nRegs (fun i => mp && mi i) ri) S.ops
    let pv := (evalGates mp mi ri C.gates).1
    C.WF ∧
    (∀ i < S.nMem, pv[C.memOut[i]?.getD 0]? = vals[S.memOut[i]?.getD 0]?) ∧
    (∀ k < 2 * S.nRegs,
      let tC := C.relPOut[k]?.getD (0, 0, 0)
      let tS := S.relPOut[k]?.getD (0, 0, 0)
      pv[tC.1]? = vals[tS.1]? ∧ pv[tC.2.1]? = vals[tS.2.1]? ∧ pv[tC.2.2]? = vals[tS.2.2]?) ∧
    (∀ k < 2 * S.nRegs, pv[C.relQOut[k]?.getD 0]? = vals[S.relQOut[k]?.getD 0]?) := by
  obtain ⟨hOpsWF, hMemLen, hRelPLen, hRelQLen, hMemBnd, hRelPBnd, hRelQBnd⟩ := hS
  -- 1. Fold `lowerStep` over `S.ops`.
  have hFoldOps : ∀ (ops : List BOp) (vals : List Bool) (gs : List GateSpec) (cur : List Origin),
      opsWF vals.length ops → LInv mp mi ri S.nMem S.nRegs vals gs [] cur →
      let r := ops.foldl (fun p op => lowerStep p.1 p.2 op) (gs, cur)
      LInv mp mi ri S.nMem S.nRegs (evalOps vals ops) r.1 [] r.2 := by
    intro ops
    induction ops with
    | nil => intro vals gs cur _ h; exact h
    | cons op ops ih =>
      intro vals gs cur ⟨hop, hops⟩ h
      have h1 := lowerStep_preserves h hop
      exact ih (vals ++ [evalOp vals op]) _ _ (by simpa using hops) h1
  have hInit := init_LInv mp mi ri S.nMem S.nRegs
  have h1 := hFoldOps S.ops _ _ _ (by rw [slpInitVals_length]; exact hOpsWF) hInit
  set initV := slpInitVals S.nMem S.nRegs (fun i => mp && mi i) ri
  set vals := evalOps initV S.ops
  have hValsLen : vals.length = S.nIn + S.ops.length := by
    rw [evalOps_length, slpInitVals_length]; rfl
  -- 2. Generic tap-list fold helper.
  let tapStep : List GateSpec × List Origin × List ℕ → ℕ → List GateSpec × List Origin × List ℕ :=
    fun p w => let (g', c', out) := tapWire p.1 p.2.1 w; (g', c', p.2.2 ++ [out])
  have hTapList : ∀ (ws : List ℕ) (gs : List GateSpec) (outs cur : List Origin) (acc : List ℕ),
      (∀ w ∈ ws, w < vals.length) →
      (∀ g ∈ acc, g < gs.length) →
      LInv mp mi ri S.nMem S.nRegs vals gs outs cur →
      let r := ws.foldl tapStep (gs, cur, acc)
      (∃ tail, r.1 = gs ++ tail) ∧
      LInv mp mi ri S.nMem S.nRegs vals r.1 (outs ++ (r.2.2.drop acc.length).map Origin.gateProbe) r.2.1 ∧
      r.2.2.length = acc.length + ws.length ∧
      (∀ j < acc.length, r.2.2[j]? = acc[j]?) ∧
      (∀ g ∈ r.2.2, g < r.1.length) ∧
      (∀ k (hk : k < ws.length), (evalGates mp mi ri r.1).1[r.2.2[acc.length + k]?.getD 0]? = vals[ws[k]]?) := by
    intro ws
    induction ws with
    | nil =>
      intro gs outs cur acc _ hacc hinv
      exact ⟨⟨[], by simp⟩, by simpa using hinv, by simp, fun _ _ => rfl, hacc, fun k hk => by simp at hk⟩
    | cons w ws ih =>
      intro gs outs cur acc hws hacc hinv
      have hw : w < vals.length := hws w (by simp)
      obtain ⟨hgOut, hinv1, hv1⟩ := tapWire_preserves hinv hw
      set t1 := tapWire gs cur w
      have ht1_len : t1.1.length = gs.length + 2 := by simp [t1, tapWire]
      have hacc1 : ∀ g ∈ acc ++ [t1.2.2], g < t1.1.length := by
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · have := hacc g h1; omega
        · rw [List.mem_singleton.mp h2]; omega
      have h2 := ih t1.1 (outs ++ [.gateProbe t1.2.2]) t1.2.1 (acc ++ [t1.2.2])
        (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hacc1 hinv1
      rcases h2.1 with ⟨tail2, htail2⟩
      set res := ws.foldl tapStep (t1.1, t1.2.1, acc ++ [t1.2.2])
      have hconsEq : (w :: ws).foldl tapStep (gs, cur, acc) = res := rfl
      have hdrop : res.2.2.drop acc.length = t1.2.2 :: res.2.2.drop (acc ++ [t1.2.2]).length := by
        have hlt : acc.length < res.2.2.length := by rw [h2.2.2.1]; simp; omega
        rw [List.drop_eq_getElem_cons hlt, List.length_append, List.length_singleton]
        congr 1
        have := h2.2.2.2.1 acc.length (by simp)
        simp only [List.getElem?_eq_getElem hlt, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at this
        exact Option.some.inj this
      refine ⟨⟨[.unary (cur[w]?.getD (.mem 0)), .unary (.gateProbe gs.length)] ++ tail2, by
          rw [hconsEq, htail2]; simp [t1, tapWire, List.append_assoc]⟩,
        by rw [hconsEq, hdrop]; simpa [List.append_assoc] using h2.2.1,
        by rw [hconsEq, h2.2.2.1]; simp; omega,
        fun j hj => by rw [hconsEq, h2.2.2.2.1 j (by simp; omega), List.getElem?_append_left hj],
        h2.2.2.2.2.1, fun k hk => ?_⟩
      cases k with
      | zero =>
        rw [hconsEq, Nat.add_zero, List.getElem_cons_zero, h2.2.2.2.1 acc.length (by simp),
          List.getElem?_append_right (le_refl _), Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        rw [htail2, (evalGates_append_prefix mp mi ri t1.1 tail2).1 t1.2.2 (by omega), hv1,
          List.getElem?_eq_getElem hw]; rfl
      | succ k =>
        have := h2.2.2.2.2.2 k (by simpa using hk)
        rw [hconsEq]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  -- 3. Tap-triple fold helper for `relPOut`.
  let tapTripleStep : List GateSpec × List Origin × List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ →
      List GateSpec × List Origin × List (ℕ × ℕ × ℕ) :=
    fun p t =>
      let (g1, c1, o0) := tapWire p.1 p.2.1 t.1
      let (g2, c2, o1) := tapWire g1 c1 t.2.1
      let (g3, c3, o2) := tapWire g2 c2 t.2.2
      (g3, c3, p.2.2 ++ [(o0, o1, o2)])
  have hTapTriples : ∀ (ts : List (ℕ × ℕ × ℕ)) (gs : List GateSpec) (outs cur : List Origin)
      (acc : List (ℕ × ℕ × ℕ)),
      (∀ t ∈ ts, t.1 < vals.length ∧ t.2.1 < vals.length ∧ t.2.2 < vals.length) →
      (∀ t ∈ acc, t.1 < gs.length ∧ t.2.1 < gs.length ∧ t.2.2 < gs.length) →
      LInv mp mi ri S.nMem S.nRegs vals gs outs cur →
      let r := ts.foldl tapTripleStep (gs, cur, acc)
      (∃ tail, r.1 = gs ++ tail) ∧
      LInv mp mi ri S.nMem S.nRegs vals r.1
        (outs ++ (r.2.2.drop acc.length).flatMap fun t => [.gateProbe t.1, .gateProbe t.2.1, .gateProbe t.2.2]) r.2.1 ∧
      r.2.2.length = acc.length + ts.length ∧
      (∀ j < acc.length, r.2.2[j]? = acc[j]?) ∧
      (∀ t ∈ r.2.2, t.1 < r.1.length ∧ t.2.1 < r.1.length ∧ t.2.2 < r.1.length) ∧
      (∀ k (hk : k < ts.length),
        let tC := r.2.2[acc.length + k]?.getD (0, 0, 0)
        (evalGates mp mi ri r.1).1[tC.1]? = vals[ts[k].1]? ∧
        (evalGates mp mi ri r.1).1[tC.2.1]? = vals[ts[k].2.1]? ∧
        (evalGates mp mi ri r.1).1[tC.2.2]? = vals[ts[k].2.2]?) := by
    intro ts
    induction ts with
    | nil =>
      intro gs outs cur acc _ hacc hinv
      exact ⟨⟨[], by simp⟩, by simpa using hinv, by simp, fun _ _ => rfl, hacc, fun k hk => by simp at hk⟩
    | cons t ts ih =>
      intro gs outs cur acc hts hacc hinv
      obtain ⟨hw0, hw1, hw2⟩ := hts t (by simp)
      obtain ⟨ho0, hi1, hv0⟩ := tapWire_preserves hinv hw0
      set r1 := tapWire gs cur t.1
      obtain ⟨ho1, hi2, hv1⟩ := tapWire_preserves hi1 hw1
      set r2 := tapWire r1.1 r1.2.1 t.2.1
      obtain ⟨ho2, hi3, hv2⟩ := tapWire_preserves hi2 hw2
      set r3 := tapWire r2.1 r2.2.1 t.2.2
      have hlen1 : r1.1.length = gs.length + 2 := by simp [r1, tapWire]
      have hlen2 : r2.1.length = r1.1.length + 2 := by simp [r2, tapWire]
      have hlen3 : r3.1.length = r2.1.length + 2 := by simp [r3, tapWire]
      have hacc3 : ∀ u ∈ acc ++ [(r1.2.2, r2.2.2, r3.2.2)],
          u.1 < r3.1.length ∧ u.2.1 < r3.1.length ∧ u.2.2 < r3.1.length := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · obtain ⟨a, b, c⟩ := hacc u h1; omega
        · rw [List.mem_singleton.mp h2]; dsimp only; omega
      have htail13 : ∃ t13, r3.1 = gs ++ t13 :=
        ⟨[.unary (cur[t.1]?.getD (.mem 0)), .unary (.gateProbe gs.length),
          .unary (r1.2.1[t.2.1]?.getD (.mem 0)), .unary (.gateProbe r1.1.length),
          .unary (r2.2.1[t.2.2]?.getD (.mem 0)), .unary (.gateProbe r2.1.length)], by
          simp [r3, r2, r1, tapWire, List.append_assoc]⟩
      have hnext := ih r3.1 (outs ++ [.gateProbe r1.2.2, .gateProbe r2.2.2, .gateProbe r3.2.2])
        r3.2.1 (acc ++ [(r1.2.2, r2.2.2, r3.2.2)])
        (fun u hu => hts u (List.mem_cons_of_mem _ hu)) hacc3 (by simpa [List.append_assoc] using hi3)
      rcases hnext.1 with ⟨tailR, htailR⟩
      rcases htail13 with ⟨t13, ht13⟩
      set res := ts.foldl tapTripleStep (r3.1, r3.2.1, acc ++ [(r1.2.2, r2.2.2, r3.2.2)])
      have hconsEq : (t :: ts).foldl tapTripleStep (gs, cur, acc) = res := rfl
      have hdrop : res.2.2.drop acc.length =
          (r1.2.2, r2.2.2, r3.2.2) :: res.2.2.drop (acc ++ [(r1.2.2, r2.2.2, r3.2.2)]).length := by
        have hlt : acc.length < res.2.2.length := by rw [hnext.2.2.1]; simp; omega
        rw [List.drop_eq_getElem_cons hlt, List.length_append, List.length_singleton]
        congr 1
        have := hnext.2.2.2.1 acc.length (by simp)
        simp only [List.getElem?_eq_getElem hlt, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at this
        exact Option.some.inj this
      refine ⟨⟨t13 ++ tailR, by rw [hconsEq, htailR, ht13, List.append_assoc]⟩,
        by rw [hconsEq, hdrop]; simpa [List.append_assoc] using hnext.2.1,
        by rw [hconsEq, hnext.2.2.1]; simp; omega,
        fun j hj => by rw [hconsEq, hnext.2.2.2.1 j (by simp; omega), List.getElem?_append_left hj],
        hnext.2.2.2.2.1, fun k hk => ?_⟩
      cases k with
      | zero =>
        rw [hconsEq, Nat.add_zero, List.getElem_cons_zero, hnext.2.2.2.1 acc.length (by simp),
          List.getElem?_append_right (le_refl _), Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        have hsub12 : ∃ x, r3.1 = r1.1 ++ x :=
          ⟨[.unary (r1.2.1[t.2.1]?.getD (.mem 0)), .unary (.gateProbe r1.1.length),
            .unary (r2.2.1[t.2.2]?.getD (.mem 0)), .unary (.gateProbe r2.1.length)], by
            simp [r3, r2, tapWire, List.append_assoc]⟩
        have hsub23 : ∃ x, r3.1 = r2.1 ++ x :=
          ⟨[.unary (r2.2.1[t.2.2]?.getD (.mem 0)), .unary (.gateProbe r2.1.length)], by
            simp [r3, tapWire]⟩
        rcases hsub12 with ⟨x12, hx12⟩
        rcases hsub23 with ⟨x23, hx23⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [htailR, (evalGates_append_prefix mp mi ri r3.1 tailR).1 r1.2.2 (by omega),
            hx12, (evalGates_append_prefix mp mi ri r1.1 x12).1 r1.2.2 (by omega), hv0,
            List.getElem?_eq_getElem hw0]; rfl
        · rw [htailR, (evalGates_append_prefix mp mi ri r3.1 tailR).1 r2.2.2 (by omega),
            hx23, (evalGates_append_prefix mp mi ri r2.1 x23).1 r2.2.2 (by omega), hv1,
            List.getElem?_eq_getElem hw1]; rfl
        · rw [htailR, (evalGates_append_prefix mp mi ri r3.1 tailR).1 r3.2.2 (by omega), hv2,
            List.getElem?_eq_getElem hw2]; rfl
      | succ k =>
        have := hnext.2.2.2.2.2 k (by simpa using hk)
        rw [hconsEq]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  -- 4. Chain the three output folds of `lowerSLP`.
  dsimp only [lowerSLP]
  set gMem := (List.range S.nMem).map fun i => GateSpec.unary (.mem i)
  set gRep := (List.range (2 * S.nRegs)).map fun k => GateSpec.unary (.report (k / 2) (k % 2 == 1))
  set gMemPos := (List.range S.nMem).map fun i => GateSpec.unary (.gateProbe i)
  set gs0 := gMem ++ gRep ++ gMemPos
  set cur0 : List Origin :=
    (List.range S.nMem).map (fun i => Origin.gateProbe (S.nIn + i)) ++
    (List.range (2 * S.nRegs)).map (fun k => Origin.gateProbe (S.nMem + k))
  set r1 := S.ops.foldl (fun p op => lowerStep p.1 p.2 op) (gs0, cur0)
  have h1' : LInv mp mi ri S.nMem S.nRegs vals r1.1 [] r1.2 := h1
  have h2 := hTapList S.memOut r1.1 [] r1.2 []
    (fun w hw => by rw [hValsLen]; exact hMemBnd w hw) (by simp) h1'
  set r2 := S.memOut.foldl (fun (acc : List GateSpec × List Origin × List ℕ) w =>
    let (g', c', out) := tapWire acc.1 acc.2.1 w; (g', c', acc.2.2 ++ [out])) (r1.1, r1.2, [])
  have h3 := hTapTriples S.relPOut r2.1 (r2.2.2.map Origin.gateProbe) r2.2.1 []
    (fun t ht => by rw [hValsLen]; exact hRelPBnd t ht) (by simp) (by simpa using h2.2.1)
  set r3 := S.relPOut.foldl (fun (acc : List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) t =>
    let (g1, c1, o0) := tapWire acc.1 acc.2.1 t.1
    let (g2, c2, o1) := tapWire g1 c1 t.2.1
    let (g3, c3, o2) := tapWire g2 c2 t.2.2
    (g3, c3, acc.2.2 ++ [(o0, o1, o2)])) (r2.1, r2.2.1, [])
  have h4 := hTapList S.relQOut r3.1
    (r2.2.2.map Origin.gateProbe ++ r3.2.2.flatMap fun t => [.gateProbe t.1, .gateProbe t.2.1, .gateProbe t.2.2])
    r3.2.1 [] (fun w hw => by rw [hValsLen]; exact hRelQBnd w hw) (by simp) (by simpa using h3.2.1)
  set r4 := S.relQOut.foldl (fun (acc : List GateSpec × List Origin × List ℕ) w =>
    let (g', c', out) := tapWire acc.1 acc.2.1 w; (g', c', acc.2.2 ++ [out])) (r3.1, r3.2.1, [])
  rcases h3.1 with ⟨tail3, htail3⟩
  rcases h4.1 with ⟨tail4, htail4⟩
  have hlen_r2_r4 : r2.1.length ≤ r4.1.length := by rw [htail4, htail3]; simp
  have hlen_r3_r4 : r3.1.length ≤ r4.1.length := by rw [htail4]; simp
  have hInvFinal := h4.2.1
  have hNodupConsumed : (GateCircuit.mk S.nMem S.nRegs r4.1 r2.2.2 r3.2.2 r4.2.2).allConsumed.Nodup := by
    have hnd := (List.nodup_append.mp hInvFinal.nodup).1
    simpa [GateCircuit.allConsumed, List.append_assoc] using hnd
  refine ⟨⟨by simpa [hMemLen] using h2.2.2.1,
    by simpa [hRelPLen] using h3.2.2.1,
    by simpa [hRelQLen] using h4.2.2.1,
    hNodupConsumed, hInvFinal.acyclic, hInvFinal.norProbe,
    fun g hg => Nat.lt_of_lt_of_le (h2.2.2.2.2.1 g hg) hlen_r2_r4,
    fun t ht => by
      obtain ⟨a, b, c⟩ := h3.2.2.2.2.1 t ht
      exact ⟨Nat.lt_of_lt_of_le a hlen_r3_r4, Nat.lt_of_lt_of_le b hlen_r3_r4, Nat.lt_of_lt_of_le c hlen_r3_r4⟩,
    h4.2.2.2.2.1, hInvFinal.memPrefix, hInvFinal.repPrefix⟩, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < S.memOut.length := by omega
    have hget := h2.2.2.2.2.2 i hi'
    simp only [List.length_nil, Nat.zero_add] at hget
    have hgLt : r2.2.2[i]?.getD 0 < r2.1.length := by
      have hi2 : i < r2.2.2.length := by rw [h2.2.2.1]; simpa using hi'
      rw [List.getElem?_eq_getElem hi2]; exact h2.2.2.2.2.1 _ (List.getElem_mem hi2)
    rw [htail4, htail3, List.append_assoc,
      (evalGates_append_prefix mp mi ri r2.1 (tail3 ++ tail4)).1 _ hgLt, hget,
      List.getElem?_eq_getElem hi']; rfl
  · intro k hk
    have hk' : k < S.relPOut.length := by omega
    have hget := h3.2.2.2.2.2 k hk'
    simp only [List.length_nil, Nat.zero_add] at hget
    have htLt : let tC := r3.2.2[k]?.getD (0, 0, 0)
        tC.1 < r3.1.length ∧ tC.2.1 < r3.1.length ∧ tC.2.2 < r3.1.length := by
      have hk3 : k < r3.2.2.length := by rw [h3.2.2.1]; simpa using hk'
      rw [List.getElem?_eq_getElem hk3]; exact h3.2.2.2.2.1 _ (List.getElem_mem hk3)
    rw [htail4,
      (evalGates_append_prefix mp mi ri r3.1 tail4).1 _ htLt.1,
      (evalGates_append_prefix mp mi ri r3.1 tail4).1 _ htLt.2.1,
      (evalGates_append_prefix mp mi ri r3.1 tail4).1 _ htLt.2.2,
      List.getElem?_eq_getElem hk']
    exact hget
  · intro k hk
    have hk' : k < S.relQOut.length := by omega
    have hget := h4.2.2.2.2.2 k hk'
    simp only [List.length_nil, Nat.zero_add] at hget
    rw [hget, List.getElem?_eq_getElem hk']; rfl

#print axioms lowerSLP_correct

end QueueCircuit
