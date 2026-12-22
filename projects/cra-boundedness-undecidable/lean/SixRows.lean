import SixBits

namespace SixRows

open BinaryCRA SixUpdates SixBlocks SixMacro SixBits SixTable

def mapPort {n m : ℕ} (f : Fin n → Fin m) : Port n → Port m
  | .body q fresh => .body (f q) fresh
  | .drain => .drain

def mapPhase {n m : ℕ} (f : Fin n → Fin m) : Phase n → Phase m
  | .ready p => .ready (mapPort f p)
  | .block p c k s => .block (mapPort f p) c k s
  | .closeOnly => .closeOnly
  | .scaling => .scaling
  | .sink => .sink

def mapConfig {n m : ℕ} (f : Fin n → Fin m) (q : Config n) : Config m :=
  ⟨⟨mapPhase f q.state.phase, q.state.flags, q.state.active⟩, q.cursor⟩

def pc {n : ℕ} (q : Config n) : ℕ :=
  match q.state.phase with
  | .ready (.body j _) | .block (.body j _) _ _ _ => j.val
  | _ => 0

def shape {n : ℕ} (q : Config n) : Config 1 := mapConfig (fun _ => 0) q

theorem pc_lt {n : ℕ} (hn : 0 < n) (q : Config n) : pc q < n := by
  obtain ⟨⟨p, _, _⟩, _⟩ := q
  cases p with
  | ready p | block p => cases p with
    | body j => exact j.isLt
    | drain => exact hn
  | _ => exact hn

theorem restore {n : ℕ} (hn : 0 < n) (q : Config n) :
    mapConfig (fun _ => ⟨pc q, pc_lt hn q⟩) (shape q) = q := by
  obtain ⟨⟨p, _, _⟩, _⟩ := q
  cases p with
  | ready p | block p => cases p <;> rfl
  | _ => rfl

theorem shape_map {n m : ℕ} (f : Fin n → Fin m) (q : Config n) :
    shape (mapConfig f q) = shape q := by
  obtain ⟨⟨p, _, _⟩, _⟩ := q
  cases p with
  | ready p | block p => cases p <;> rfl
  | _ => rfl

theorem out_map {n m : ℕ} (f : Fin n → Fin m) (q : Config n) :
    out (mapConfig f q) = out q := by
  obtain ⟨⟨p, _, _⟩, _⟩ := q
  cases p <;> rfl

def origin : Config 1 := ⟨⟨.ready (.body 0 true), (true, true), false⟩, 0⟩

private def bools := [false, true]
private def ports : List (Port 1) := [.body 0 false, .body 0 true, .drain]
private def changes : List Change := [.body false false, .body false true,
  .body true false, .body true true, .drain]
private def stages : List Stage := [.fields, .half, .pairs]

private def phases : List (Phase 1) :=
  [.closeOnly, .scaling, .sink] ++ ports.map .ready ++
    (ports.flatMap fun p => changes.flatMap fun c => stages.flatMap fun k =>
      bools.map fun s => .block p c k s)

private theorem port_mem (p : Port 1) : p ∈ ports := by
  cases p with
  | drain => simp [ports]
  | body q f => have : q = 0 := Subsingleton.elim _ _; subst q; cases f <;> simp [ports]

private theorem change_mem (c : Change) : c ∈ changes := by
  cases c with
  | drain => simp [changes]
  | body j p => cases j <;> cases p <;> simp [changes]

private theorem stage_mem (s : Stage) : s ∈ stages := by cases s <;> simp [stages]
private theorem bool_mem (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

private theorem phase_mem (p : Phase 1) : p ∈ phases := by
  cases p with
  | ready p => simp [phases, port_mem]
  | block p c k s =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨p, port_mem p, List.mem_flatMap.mpr
      ⟨c, change_mem c, List.mem_flatMap.mpr ⟨k, stage_mem k, List.mem_map_of_mem (bool_mem s)⟩⟩⟩
  | _ => simp [phases]

/-- A fixed list of parser shapes. Row zero uses the initial shape.
    The duplicate initial shape does not affect evaluation. -/
def shapes : List (Config 1) := origin :: (phases.flatMap fun p =>
  bools.flatMap fun f => bools.flatMap fun g => bools.flatMap fun a =>
    (List.finRange 15).map fun i => ⟨⟨p, (f, g), a⟩, i⟩)

theorem shape_mem (q : Config 1) : q ∈ shapes := by
  obtain ⟨⟨p, f, a⟩, i⟩ := q
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨p, phase_mem p, List.mem_flatMap.mpr
    ⟨f.1, bool_mem _, List.mem_flatMap.mpr ⟨f.2, bool_mem _, List.mem_flatMap.mpr
      ⟨a, bool_mem a, List.mem_map_of_mem (List.mem_finRange i)⟩⟩⟩⟩

def width : ℕ := shapes.length

theorem width_pos : 0 < width := by
  unfold width shapes
  rw [List.length_cons]
  omega

def tag (q : Config 1) : ℕ := shapes.idxOf q

theorem tag_lt (q : Config 1) : tag q < width := List.idxOf_lt_length_iff.mpr (shape_mem q)

def untag (i : ℕ) : Config 1 := shapes.getD i origin

theorem untag_tag (q : Config 1) : untag (tag q) = q := by
  rw [untag, List.getD_eq_getElem?_getD]
  simp [tag, List.getElem?_idxOf (shape_mem q)]

theorem tag_origin : tag origin = 0 := by
  unfold tag shapes
  rw [List.idxOf_cons_self]

/-- State 0 means reset, state 1 means keep the current DFA row, and states
    2 through 7 ask for a DFA edge. The Boolean fixes the acceptance test. -/
def stub (ok : Bool) : OpDFA :=
  ⟨8, by decide, fun _ op => ⟨2 + opToNat op, by have := opToNat_lt op; omega⟩,
    fun _ => ok⟩

def resolve (D : OpDFA) (q : Fin D.size) (j : Fin 8) : Fin D.size :=
  if j.val = 0 then ⟨0, D.hpos⟩
  else if j.val = 1 then q
  else D.step q (natToOp (j.val - 2))

@[simp] theorem resolve_zero (D : OpDFA) (q : Fin D.size) :
    resolve D q 0 = ⟨0, D.hpos⟩ := rfl

@[simp] theorem resolve_one (D : OpDFA) (q : Fin D.size) : resolve D q 1 = q := rfl

@[simp] theorem resolve_step (D : OpDFA) (q : Fin D.size) (b : Bool) (op) :
    resolve D q ((stub b).step (1 : Fin 8) op) = D.step q op := by
  have hs : 2 + opToNat op - 2 = opToNat op := by omega
  simp [resolve, stub, show 2 + opToNat op ≠ 1 by omega, hs, natToOp_opToNat]

def stubStep (s : Config 1) (a b : Bool) : Config 8 × Action :=
  consume (stub a) (mapConfig (fun _ => (1 : Fin 8)) s) b

theorem step_stub (D : OpDFA) (q : Fin D.size) (s : Config 1) (b : Bool) :
    consume D (mapConfig (fun _ => q) s) b =
      let (r, a) := stubStep s (D.accept q) b
      (mapConfig (resolve D q) r, a) := by
  obtain ⟨⟨p, f, a⟩, i⟩ := s
  unfold stubStep consume
  cases h : advanceBit i b with
  | mk j o =>
    cases o with
    | none =>
      cases p with
      | ready p | block p => cases p <;> simp [mapConfig, mapPhase, mapPort, h]
      | _ => simp [mapConfig, mapPhase, h]
    | some o =>
      cases o with
      | none => simp [mapConfig, mapPhase, h, deliver, dead]
      | some t =>
        cases p with
        | ready p =>
          cases p with
          | body r fresh =>
            cases t with
            | test k =>
              cases hg : getFlag f k <;>
                simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead, hg]
            | enter =>
              cases ha : D.accept q <;>
                simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead, ha, stub]
            | «seal» => cases fresh <;> simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead]
            | _ => simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead]
          | drain =>
            cases t with
            | move j p => cases j <;> cases p <;>
                simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead]
            | test j => cases j <;> cases hg : getFlag f false <;>
                simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead, hg]
            | _ => simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead]
        | block p c k s =>
          cases p <;> cases k <;> cases t <;>
            simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead]
        | closeOnly | scaling | sink =>
          cases t <;> simp [mapConfig, mapPhase, mapPort, h, deliver, advance, dead, initial] <;> rfl

def pack {n : ℕ} (q : Fin n) (s : Config 1) : Fin (n * width) :=
  ⟨q.val * width + tag s, calc
    _ < q.val * width + width := Nat.add_lt_add_left (tag_lt s) _
    _ = (q.val + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ n * width := Nat.mul_le_mul_right _ q.isLt⟩

def address {n : ℕ} (i : Fin (n * width)) : Fin n :=
  ⟨i.val / width, (Nat.div_lt_iff_lt_mul width_pos).2 i.isLt⟩

def decode {n : ℕ} (i : Fin (n * width)) : Config n :=
  mapConfig (fun _ => address i) (untag (i.val % width))

theorem decode_pack {n : ℕ} (q : Fin n) (s : Config 1) :
    decode (pack q s) = mapConfig (fun _ => q) s := by
  have hm : (q.val * width + tag s) % width = tag s := by
    rw [Nat.add_comm, Nat.mul_comm q.val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (tag_lt s)]
  have hd : (q.val * width + tag s) / width = q.val := by
    rw [Nat.add_comm, Nat.mul_comm q.val, Nat.add_mul_div_left _ _ width_pos,
      Nat.div_eq_of_lt (tag_lt s), Nat.zero_add]
  have ha : address (pack q s) = q := Fin.ext hd
  unfold decode
  rw [ha]
  change mapConfig (fun _ => q) (untag ((q.val * width + tag s) % width)) = _
  rw [hm, untag_tag]

def move (D : OpDFA) (i : Fin (D.size * width)) (b : Bool) :
    Fin (D.size * width) × Action :=
  let q := address i
  let (r, a) := stubStep (untag (i.val % width)) (D.accept q) b
  (pack (resolve D q ⟨pc r, pc_lt (by decide) r⟩) (shape r), a)

private theorem restore_map {n : ℕ} (f : Fin 8 → Fin n) (r : Config 8) :
    mapConfig (fun _ => f ⟨pc r, pc_lt (by decide) r⟩) (shape r) = mapConfig f r := by
  obtain ⟨⟨p, _, _⟩, _⟩ := r
  cases p with
  | ready p | block p => cases p <;> rfl
  | _ => rfl

theorem move_decode (D : OpDFA) (i : Fin (D.size * width)) (b : Bool) :
    (decode (move D i b).1, (move D i b).2) = consume D (decode i) b := by
  change _ = consume D (mapConfig (fun _ => address i) (untag (i.val % width))) b
  rw [step_stub]
  unfold move
  cases h : stubStep (untag (i.val % width)) (D.accept (address i)) b
  simp only [decode_pack, restore_map, h]

def controller (D : OpDFA) : Controller (D.size * width) :=
  ⟨move D, fun i => out (untag (i.val % width))⟩

theorem size_pos (D : OpDFA) : 0 < D.size * width := Nat.mul_pos D.hpos width_pos

theorem decode_zero (D : OpDFA) :
    decode (⟨0, size_pos D⟩ : Fin (D.size * width)) = start D := by
  have hz : pack (⟨0, D.hpos⟩ : Fin D.size) origin = ⟨0, size_pos D⟩ :=
    Fin.ext (by simp [pack, tag_origin])
  rw [← hz, decode_pack]
  rfl

theorem out_decode (D : OpDFA) (i : Fin (D.size * width)) :
    (controller D).out i = out (decode i) := (out_map _ _).symm

theorem eval_decode {α : Type} (D : OpDFA) (f : α → Action → α)
    (i : Fin (D.size * width)) (v : α) (w : List Bool) :
    (let (j, u) := w.foldl (fun (j, u) b =>
      let (k, a) := move D j b
      (k, f u a)) (i, v)
     (decode j, u)) = evalBits D f (decode i, v) w := by
  induction w generalizing i v with
  | nil => rfl
  | cons b w ih =>
    simp only [List.foldl_cons, evalBits_cons]
    rw [← move_decode]
    cases move D i b with
    | mk j a => exact ih j (f v a)

theorem cost_int (D : OpDFA) (w : List Bool) :
    Challenge.cost (controller D).code w =
      let (q, v) := evalBits D stepInt (start D, fun _ => 0) w
      Challenge.evalExpr (fun i => (v i : Challenge.Value)) (out q).expr := by
  rw [Controller.cost_int _ (size_pos D)]
  have h := eval_decode D stepInt ⟨0, size_pos D⟩ (fun _ => 0) w
  rw [decode_zero] at h
  unfold Controller.stepI
  rw [← h]
  simp only [controller, out_map, decode]

theorem cost_rat (D : OpDFA) (w : List Bool) :
    SixChallenge.costRat (controller D).code w =
      let (q, v) := evalBits D stepRat (start D, fun _ => 1) w
      SixChallenge.evalRat v (out q).expr := by
  rw [Controller.cost_rat _ (size_pos D)]
  have h := eval_decode D stepRat ⟨0, size_pos D⟩ (fun _ => 1) w
  rw [decode_zero] at h
  unfold Controller.stepR
  rw [← h]
  simp only [controller, out_map, decode]

end SixRows

#print axioms SixRows.cost_int
#print axioms SixRows.cost_rat
