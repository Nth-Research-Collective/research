import Computability
import CircuitNetwork
import RegisterCompiler

/-! Proves that the full compiler
`n ↦ compileNetwork (lowerSLP (controllerSLP (compileProg c n)))`
is primitive recursive (hence `Computable`) for every `c : Nat.Partrec.Code`.
All auxiliary `Primcodable` instances are declared `local instance` so that no
new global instances are exported into downstream proofs or `Challenge.frozen`. -/

namespace QueueCircuit

open Challenge QueueController
open Nat.Partrec (Code)

/-! ### 1. Local `Primcodable` encodings and equivalence lemmas -/

private def instrEquiv : Instr ℕ ℕ ≃ Unit ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) where
  toFun
    | .halt => Sum.inl ()
    | .inc r n => Sum.inr (Sum.inl (r, n))
    | .dec r sp sz => Sum.inr (Sum.inr (r, sp, sz))
  invFun
    | Sum.inl () => .halt
    | Sum.inr (Sum.inl (r, n)) => .inc r n
    | Sum.inr (Sum.inr (r, sp, sz)) => .dec r sp sz
  left_inv := fun i => by cases i <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | ⟨r, n⟩ | ⟨r, sp, sz⟩ <;> rfl

local instance : Primcodable (Instr ℕ ℕ) := Primcodable.ofEquiv _ instrEquiv
private theorem instrTo_primrec : Primrec instrEquiv := Primrec.of_equiv
private theorem instrOf_primrec : Primrec instrEquiv.symm := Primrec.of_equiv_symm

private def finProgEquiv : FinProg ≃ ℕ × List (Instr ℕ ℕ) × ℕ where
  toFun P := (P.nRegs, P.code, P.entry)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun P => by cases P; rfl
  right_inv := fun _ => rfl

local instance : Primcodable FinProg := Primcodable.ofEquiv _ finProgEquiv
private theorem finProgTo_primrec : Primrec finProgEquiv := Primrec.of_equiv
private theorem finProgOf_primrec : Primrec finProgEquiv.symm := Primrec.of_equiv_symm

private def bOpEquiv : BOp ≃ Unit ⊕ ℕ ⊕ (ℕ × ℕ) where
  toFun
    | .const1 => Sum.inl ()
    | .not w => Sum.inr (Sum.inl w)
    | .nor w0 w1 => Sum.inr (Sum.inr (w0, w1))
  invFun
    | Sum.inl () => .const1
    | Sum.inr (Sum.inl w) => .not w
    | Sum.inr (Sum.inr (w0, w1)) => .nor w0 w1
  left_inv := fun op => by cases op <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | w | ⟨w0, w1⟩ <;> rfl

local instance : Primcodable BOp := Primcodable.ofEquiv _ bOpEquiv
private theorem bOpTo_primrec : Primrec bOpEquiv := Primrec.of_equiv
private theorem bOpOf_primrec : Primrec bOpEquiv.symm := Primrec.of_equiv_symm

private def slpEquiv : SLP ≃ ℕ × ℕ × List BOp × List ℕ × List (ℕ × ℕ × ℕ) × List ℕ where
  toFun S := (S.nMem, S.nRegs, S.ops, S.memOut, S.relPOut, S.relQOut)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv := fun S => by cases S; rfl
  right_inv := fun _ => rfl

local instance : Primcodable SLP := Primcodable.ofEquiv _ slpEquiv
private theorem slpTo_primrec : Primrec slpEquiv := Primrec.of_equiv
private theorem slpOf_primrec : Primrec slpEquiv.symm := Primrec.of_equiv_symm

private def phaseWiresEquiv : PhaseWires ≃ List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun p := (p.ops, p.s2W, p.s3W, p.newPh1W, p.newPh2W, p.newJustW, p.newTZW, p.oneW, p.zeroW)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv := fun p => by cases p; rfl
  right_inv := fun _ => rfl

local instance : Primcodable PhaseWires := Primcodable.ofEquiv _ phaseWiresEquiv
private theorem phaseWiresTo_primrec : Primrec phaseWiresEquiv := Primrec.of_equiv
private theorem phaseWiresOf_primrec : Primrec phaseWiresEquiv.symm := Primrec.of_equiv_symm

private def originEquiv : Origin ≃ ℕ ⊕ (ℕ × Bool) ⊕ ℕ ⊕ ℕ where
  toFun
    | .mem i => Sum.inl i
    | .report r side => Sum.inr (Sum.inl (r, side))
    | .gateProbe g => Sum.inr (Sum.inr (Sum.inl g))
    | .gateCont g => Sum.inr (Sum.inr (Sum.inr g))
  invFun
    | Sum.inl i => .mem i
    | Sum.inr (Sum.inl (r, side)) => .report r side
    | Sum.inr (Sum.inr (Sum.inl g)) => .gateProbe g
    | Sum.inr (Sum.inr (Sum.inr g)) => .gateCont g
  left_inv := fun o => by cases o <;> rfl
  right_inv := fun x => by rcases x with i | ⟨r, side⟩ | g | g <;> rfl

local instance : Primcodable Origin := Primcodable.ofEquiv _ originEquiv
private theorem originTo_primrec : Primrec originEquiv := Primrec.of_equiv
private theorem originOf_primrec : Primrec originEquiv.symm := Primrec.of_equiv_symm

private def gateSpecEquiv : GateSpec ≃ Unit ⊕ Origin ⊕ (Origin × Origin) where
  toFun
    | .const1 => Sum.inl ()
    | .unary s => Sum.inr (Sum.inl s)
    | .nor s0 s1 => Sum.inr (Sum.inr (s0, s1))
  invFun
    | Sum.inl () => .const1
    | Sum.inr (Sum.inl s) => .unary s
    | Sum.inr (Sum.inr (s0, s1)) => .nor s0 s1
  left_inv := fun g => by cases g <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | s | ⟨s0, s1⟩ <;> rfl

local instance : Primcodable GateSpec := Primcodable.ofEquiv _ gateSpecEquiv
private theorem gateSpecTo_primrec : Primrec gateSpecEquiv := Primrec.of_equiv
private theorem gateSpecOf_primrec : Primrec gateSpecEquiv.symm := Primrec.of_equiv_symm

private def gateCircuitEquiv :
    GateCircuit ≃ ℕ × ℕ × List GateSpec × List ℕ × List (ℕ × ℕ × ℕ) × List ℕ where
  toFun C := (C.nMem, C.nRegs, C.gates, C.memOut, C.relPOut, C.relQOut)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv := fun C => by cases C; rfl
  right_inv := fun _ => rfl

local instance : Primcodable GateCircuit := Primcodable.ofEquiv _ gateCircuitEquiv
private theorem gateCircuitTo_primrec : Primrec gateCircuitEquiv := Primrec.of_equiv
private theorem gateCircuitOf_primrec : Primrec gateCircuitEquiv.symm := Primrec.of_equiv_symm

private def consumerEquiv : Consumer ≃ ℕ ⊕ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ ℕ where
  toFun
    | .gate0 g => Sum.inl g
    | .gate1 g => Sum.inr (Sum.inl g)
    | .mem i => Sum.inr (Sum.inr (Sum.inl i))
    | .relP k j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))
    | .relQ k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun
    | Sum.inl g => .gate0 g
    | Sum.inr (Sum.inl g) => .gate1 g
    | Sum.inr (Sum.inr (Sum.inl i)) => .mem i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))) => .relP k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .relQ k
  left_inv := fun c => by cases c <;> rfl
  right_inv := fun x => by rcases x with g | g | i | ⟨k, j⟩ | k <;> rfl

local instance : Primcodable Consumer := Primcodable.ofEquiv _ consumerEquiv
private theorem consumerTo_primrec : Primrec consumerEquiv := Primrec.of_equiv
private theorem consumerOf_primrec : Primrec consumerEquiv.symm := Primrec.of_equiv_symm

attribute [local irreducible] Primrec

/-! ### 2. Generic `Primrec` combinators (linear-size `let` binding, case splits, folds) -/

private theorem primrec_let {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    (f : α → β) (g : α × β → σ) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => g (a, f a)) :=
  hg.comp (Primrec.id.pair hf)

private theorem ifBool_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {f g : α → σ} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if c a then f a else g a) :=
  (Primrec.cond hc hf hg).of_eq fun a => by cases c a <;> rfl

private theorem listFilterMap_eq_flatMap {β σ : Type} (l : List β) (g : β → Option σ) :
    l.filterMap g = l.flatMap (fun b => Option.casesOn (g b) [] (fun s => [s])) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases h : g b <;> simp [h, ih]

private theorem listFilterMap_primrec {α β σ : Type} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → β → Option σ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).filterMap (g a)) := by
  have hsing : Primrec (fun p : (α × β) × σ => [p.2]) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.const [])
  have hstep : Primrec (fun p : α × β =>
      Option.casesOn (motive := fun _ => List σ) (g p.1 p.2) [] (fun s => [s])) :=
    Primrec.option_casesOn hg (Primrec.const []) hsing.to₂
  exact (Primrec.list_flatMap hf hstep.to₂).of_eq fun a =>
    (listFilterMap_eq_flatMap (f a) (g a)).symm

private theorem getElemD_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    {l : α → List σ} {i : α → ℕ} {d : α → σ}
    (hl : Primrec l) (hi : Primrec i) (hd : Primrec d) :
    Primrec (fun a => (l a)[i a]?.getD (d a)) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp hl hi) hd

private theorem buildMap_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    {ops : α → List BOp} {m : α → ℕ} {f : α → List BOp → ℕ → List BOp × σ}
    (hops : Primrec ops) (hm : Primrec m)
    (hf : Primrec (fun x : α × List BOp × ℕ => f x.1 x.2.1 x.2.2)) :
    Primrec (fun a => buildMap (ops a) (m a) (f a)) := by
  unfold buildMap
  have hstep : Primrec (fun z : α × (List BOp × List σ) × ℕ =>
      let r := f z.1 z.2.1.1 z.2.2
      (r.1, z.2.1.2 ++ [r.2])) := by
    have hr : Primrec (fun z : α × (List BOp × List σ) × ℕ => f z.1 z.2.1.1 z.2.2) :=
      hf.comp (Primrec.fst.pair ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)))
    exact primrec_let _ (fun w : (α × (List BOp × List σ) × ℕ) × (List BOp × σ) =>
      (w.2.1, w.1.2.1.2 ++ [w.2.2])) hr
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.list_concat.comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl (Primrec.list_range.comp hm)
    (hops.pair (Primrec.const [])) hstep.to₂

private theorem instrCases_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    {f : α → Instr ℕ ℕ} {hHalt : α → σ}
    {hInc : α → ℕ × ℕ → σ} {hDec : α → ℕ × ℕ × ℕ → σ}
    (hf : Primrec f) (h0 : Primrec hHalt) (h1 : Primrec₂ hInc) (h2 : Primrec₂ hDec) :
    Primrec (fun a => match f a with
      | .halt => hHalt a
      | .inc r n => hInc a (r, n)
      | .dec r sp sz => hDec a (r, sp, sz)) := by
  have he : Primrec (fun a => instrEquiv (f a)) := instrTo_primrec.comp hf
  have h := Primrec.sumCasesOn he
    (h0.comp Primrec.fst).to₂
    (Primrec.sumCasesOn Primrec.snd
      (h1.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (h2.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact h.of_eq fun a => by cases f a <;> rfl

private theorem originCases_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    {f : α → Origin} {hMem : α → ℕ → σ} {hRep : α → ℕ × Bool → σ}
    {hGP : α → ℕ → σ} {hGC : α → ℕ → σ}
    (hf : Primrec f) (h0 : Primrec₂ hMem) (h1 : Primrec₂ hRep)
    (h2 : Primrec₂ hGP) (h3 : Primrec₂ hGC) :
    Primrec (fun a => match f a with
      | .mem i => hMem a i
      | .report r side => hRep a (r, side)
      | .gateProbe g => hGP a g
      | .gateCont g => hGC a g) := by
  have he : Primrec (fun a => originEquiv (f a)) := originTo_primrec.comp hf
  have h := Primrec.sumCasesOn he h0
    (Primrec.sumCasesOn Primrec.snd
      (h1.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (Primrec.sumCasesOn Primrec.snd
        (h2.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right)
        (h3.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right)).to₂).to₂
  exact h.of_eq fun a => by cases f a <;> rfl

private theorem gateSpecCases_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    {f : α → GateSpec} {hC : α → σ} {hU : α → Origin → σ} {hN : α → Origin × Origin → σ}
    (hf : Primrec f) (h0 : Primrec hC) (h1 : Primrec₂ hU) (h2 : Primrec₂ hN) :
    Primrec (fun a => match f a with
      | .const1 => hC a
      | .unary s => hU a s
      | .nor s0 s1 => hN a (s0, s1)) := by
  have he : Primrec (fun a => gateSpecEquiv (f a)) := gateSpecTo_primrec.comp hf
  have h := Primrec.sumCasesOn he
    (h0.comp Primrec.fst).to₂
    (Primrec.sumCasesOn Primrec.snd
      (h1.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (h2.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact h.of_eq fun a => by cases f a <;> rfl

private theorem consumerCases_primrec {α σ : Type} [Primcodable α] [Primcodable σ]
    {f : α → Consumer} {hG0 : α → ℕ → σ} {hG1 : α → ℕ → σ} {hMem : α → ℕ → σ}
    {hRP : α → ℕ × ℕ → σ} {hRQ : α → ℕ → σ}
    (hf : Primrec f) (h0 : Primrec₂ hG0) (h1 : Primrec₂ hG1) (h2 : Primrec₂ hMem)
    (h3 : Primrec₂ hRP) (h4 : Primrec₂ hRQ) :
    Primrec (fun a => match f a with
      | .gate0 g => hG0 a g
      | .gate1 g => hG1 a g
      | .mem i => hMem a i
      | .relP k j => hRP a (k, j)
      | .relQ k => hRQ a k) := by
  have he : Primrec (fun a => consumerEquiv (f a)) := consumerTo_primrec.comp hf
  have h := Primrec.sumCasesOn he h0
    (Primrec.sumCasesOn Primrec.snd
      (h1.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (Primrec.sumCasesOn Primrec.snd
        (h2.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right)
        (Primrec.sumCasesOn Primrec.snd
          (h3.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left)))
            Primrec₂.right)
          (h4.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left)))
            Primrec₂.right)).to₂).to₂).to₂
  exact h.of_eq fun a => by cases f a <;> rfl

/-! ### 3. `compileProg c` is primitive recursive -/

private theorem instrInc_primrec : Primrec₂ (fun r n : ℕ => Instr.inc r n) :=
  (instrOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))).to₂

private theorem instrDec_primrec : Primrec (fun t : ℕ × ℕ × ℕ => Instr.dec t.1 t.2.1 t.2.2) :=
  instrOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id))

private theorem shiftInstr_primrec : Primrec₂ shiftInstr := by
  have h := instrCases_primrec (f := fun p : ℕ × Instr ℕ ℕ => p.2) Primrec.snd
    (Primrec.const .halt)
    (instrInc_primrec.comp₂
      (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.nat_add.comp₂ (Primrec.fst.comp₂ Primrec₂.left) (Primrec.snd.comp₂ Primrec₂.right)))
    (instrDec_primrec.comp
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))).to₂
  exact h.to₂.of_eq fun off i => by cases i <;> rfl

private theorem compileProg_primrec (c : Code) : Primrec (compileProg c) := by
  have hpref : Primrec (fun n : ℕ => (List.range n).map (fun i => Instr.inc 0 (i + 1))) :=
    Primrec.list_map Primrec.list_range
      (instrInc_primrec.comp₂ (Primrec.const 0) (Primrec.succ.comp₂ Primrec₂.right))
  have hshift : Primrec (fun n : ℕ => shiftProg n (bodyCode c)) :=
    Primrec.list_map (Primrec.const (bodyCode c))
      (shiftInstr_primrec.comp₂ Primrec₂.left Primrec₂.right)
  have hcode : Primrec (fun n : ℕ =>
      (List.range n).map (fun i => Instr.inc 0 (i + 1)) ++ shiftProg n (bodyCode c)) :=
    Primrec.list_append.comp hpref hshift
  exact finProgOf_primrec.comp
    ((Primrec.const (bodyNRegs c)).pair (hcode.pair (Primrec.const 0)))

/-! ### 4. `controllerSLP` is primitive recursive -/

private theorem finProg_nRegs_primrec : Primrec FinProg.nRegs :=
  Primrec.fst.comp finProgTo_primrec

private theorem finProg_code_primrec : Primrec FinProg.code :=
  Primrec.fst.comp (Primrec.snd.comp finProgTo_primrec)

private theorem finProg_entry_primrec : Primrec FinProg.entry :=
  Primrec.snd.comp (Primrec.snd.comp finProgTo_primrec)

private theorem finProg_prog_primrec : Primrec₂ FinProg.prog := by
  have h : Primrec (fun t : FinProg × ℕ => t.1.code[t.2]?.getD .halt) :=
    getElemD_primrec (finProg_code_primrec.comp Primrec.fst) Primrec.snd (Primrec.const Instr.halt)
  exact h.to₂

private theorem memCount_primrec : Primrec memCount := by
  unfold memCount
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp (Primrec.const 3) finProg_nRegs_primrec))
    (Primrec.list_length.comp finProg_code_primrec)

private theorem nIn_finProg_primrec : Primrec (fun P : FinProg => memCount P + 2 * P.nRegs) :=
  Primrec.nat_add.comp memCount_primrec
    (Primrec.nat_mul.comp (Primrec.const 2) finProg_nRegs_primrec)

private theorem bOpNot_primrec : Primrec BOp.not :=
  bOpOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))

private theorem bOpNor_primrec : Primrec₂ BOp.nor :=
  (bOpOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id))).to₂

private theorem bPush_primrec :
    Primrec (fun t : ℕ × List BOp × BOp => bPush t.1 t.2.1 t.2.2) := by
  unfold bPush
  exact (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).pair
    (Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))

private theorem bConst1_primrec : Primrec₂ bConst1 :=
  (bPush_primrec.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const BOp.const1)))).to₂

private theorem bNot_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ => bNot t.1 t.2.1 t.2.2) :=
  bPush_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    (bOpNot_primrec.comp (Primrec.snd.comp Primrec.snd))))

private theorem bConst0_primrec : Primrec₂ bConst0 := by
  unfold bConst0
  refine (primrec_let (fun t : ℕ × List BOp => bConst1 t.1 t.2)
    (fun w => bNot w.1.1 w.2.1 w.2.2) bConst1_primrec
    (bNot_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).to₂

private theorem bNor_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ => bNor t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  bPush_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    (bOpNor_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

private theorem bOr_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ => bOr t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold bOr
  exact primrec_let _ (fun w : (ℕ × List BOp × ℕ × ℕ) × (List BOp × ℕ) => bNot w.1.1 w.2.1 w.2.2)
    bNor_primrec (bNot_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))

private theorem bAnd_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ => bAnd t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold bAnd
  refine primrec_let (fun t : ℕ × List BOp × ℕ × ℕ => bNot t.1 t.2.1 t.2.2.1)
    (fun w => let r2 := bNot w.1.1 w.2.1 w.1.2.2.2; bNor w.1.1 r2.1 w.2.2 r2.2)
    (bNot_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun w : (ℕ × List BOp × ℕ × ℕ) × (List BOp × ℕ) => bNot w.1.1 w.2.1 w.1.2.2.2)
    (fun w => bNor w.1.1.1 w.2.1 w.1.2.2 w.2.2)
    (bNot_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))) ?_
  exact bNor_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
    ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))))

private theorem bXor_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ => bXor t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold bXor
  refine primrec_let (fun t : ℕ × List BOp × ℕ × ℕ => bNot t.1 t.2.1 t.2.2.1)
    (fun a => let r2 := bNot a.1.1 a.2.1 a.1.2.2.2; let r3 := bAnd a.1.1 r2.1 a.1.2.2.1 r2.2;
      let r4 := bAnd a.1.1 r3.1 a.2.2 a.1.2.2.2; bOr a.1.1 r4.1 r3.2 r4.2)
    (bNot_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun a : (ℕ × List BOp × ℕ × ℕ) × (List BOp × ℕ) => bNot a.1.1 a.2.1 a.1.2.2.2)
    (fun a => let r3 := bAnd a.1.1.1 a.2.1 a.1.1.2.2.1 a.2.2;
      let r4 := bAnd a.1.1.1 r3.1 a.1.2.2 a.1.1.2.2.2; bOr a.1.1.1 r4.1 r3.2 r4.2)
    (bNot_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))) ?_
  refine primrec_let (fun a : ((ℕ × List BOp × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1 a.2.1 a.1.1.2.2.1 a.2.2)
    (fun a => let r4 := bAnd a.1.1.1.1 a.2.1 a.1.1.2.2 a.1.1.1.2.2.2; bOr a.1.1.1.1 r4.1 a.2.2 r4.2)
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
          (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun a : (((ℕ × List BOp × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1.1 a.2.1 a.1.1.2.2 a.1.1.1.2.2.2)
    (fun a => bOr a.1.1.1.1.1 a.2.1 a.1.2.2 a.2.2)
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))))) ?_
  exact bOr_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
    ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))))

private theorem bMux_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ × ℕ => bMux t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  unfold bMux
  refine primrec_let (fun t : ℕ × List BOp × ℕ × ℕ × ℕ => bNot t.1 t.2.1 t.2.2.1)
    (fun a => let r2 := bAnd a.1.1 a.2.1 a.1.2.2.1 a.1.2.2.2.1;
      let r3 := bAnd a.1.1 r2.1 a.2.2 a.1.2.2.2.2; bOr a.1.1 r3.1 r2.2 r3.2)
    (bNot_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun a : (ℕ × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
      bAnd a.1.1 a.2.1 a.1.2.2.1 a.1.2.2.2.1)
    (fun a => let r3 := bAnd a.1.1.1 a.2.1 a.1.2.2 a.1.1.2.2.2.2; bOr a.1.1.1 r3.1 a.2.2 r3.2)
    (bAnd_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))) ?_
  refine primrec_let (fun a : ((ℕ × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1 a.2.1 a.1.2.2 a.1.1.2.2.2.2)
    (fun a => bOr a.1.1.1.1 a.2.1 a.1.2.2 a.2.2)
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))))) ?_
  exact bOr_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
    ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))))

private theorem bOrList_eq_foldr (nIn : ℕ) (ops : List BOp) (ws : List ℕ) :
    bOrList nIn ops ws =
      ws.foldr (fun w r => bOr nIn r.1 w r.2) (bConst0 nIn ops) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bOrList, ih]

private theorem bOrList_primrec :
    Primrec (fun t : ℕ × List BOp × List ℕ => bOrList t.1 t.2.1 t.2.2) := by
  have h := Primrec.list_foldr
    (f := fun t : ℕ × List BOp × List ℕ => t.2.2)
    (Primrec.snd.comp Primrec.snd)
    (bConst0_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (bOr_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.fst.comp Primrec.snd).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))).to₂
  exact h.of_eq fun t => (bOrList_eq_foldr t.1 t.2.1 t.2.2).symm

attribute [local irreducible] bPush bConst1 bNot bConst0 bNor bOr bAnd bXor bMux bOrList

private theorem slpSw_primrec : Primrec slpSw := by
  unfold slpSw
  refine buildMap_primrec (Primrec.const []) finProg_nRegs_primrec ?_
  refine primrec_let (fun x : FinProg × List BOp × ℕ =>
      bMux (memCount x.1 + 2 * x.1.nRegs) x.2.1 (idxSender x.2.2)
        (idxRep x.1 x.2.2 false) (idxRep x.1 x.2.2 true))
    (fun w => bAnd (memCount w.1.1 + 2 * w.1.1.nRegs) w.2.1 idxReady w.2.2) ?_ ?_
  · have hnIn : Primrec (fun x : FinProg × List BOp × ℕ => memCount x.1 + 2 * x.1.nRegs) :=
      nIn_finProg_primrec.comp Primrec.fst
    have hS : Primrec (fun x : FinProg × List BOp × ℕ => idxSender x.2.2) :=
      Primrec.nat_add.comp (Primrec.const 5) (Primrec.snd.comp Primrec.snd)
    have hRF : Primrec (fun x : FinProg × List BOp × ℕ => idxRep x.1 x.2.2 false) :=
      Primrec.nat_add.comp (memCount_primrec.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
          (Primrec.const 0))
    have hRT : Primrec (fun x : FinProg × List BOp × ℕ => idxRep x.1 x.2.2 true) :=
      Primrec.nat_add.comp (memCount_primrec.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
          (Primrec.const 1))
    exact bMux_primrec.comp (hnIn.pair ((Primrec.fst.comp Primrec.snd).pair
      (hS.pair (hRF.pair hRT))))
  · exact bAnd_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.const idxReady).pair (Primrec.snd.comp Primrec.snd))))

private theorem slpNS_primrec :
    Primrec (fun t : FinProg × List BOp × List ℕ => slpNS t.1 t.2.1 t.2.2) := by
  unfold slpNS
  refine buildMap_primrec (Primrec.fst.comp Primrec.snd) (finProg_nRegs_primrec.comp Primrec.fst) ?_
  refine primrec_let (fun x : (FinProg × List BOp × List ℕ) × List BOp × ℕ =>
      bXor (memCount x.1.1 + 2 * x.1.1.nRegs) x.2.1 (idxSender x.2.2) (x.1.2.2[x.2.2]?.getD 0))
    (fun w => bAnd (memCount w.1.1.1 + 2 * w.1.1.1.nRegs) w.2.1 idxReady w.2.2) ?_ ?_
  · have hnIn : Primrec (fun x : (FinProg × List BOp × List ℕ) × List BOp × ℕ =>
        memCount x.1.1 + 2 * x.1.1.nRegs) :=
      nIn_finProg_primrec.comp (Primrec.fst.comp Primrec.fst)
    have hS : Primrec (fun x : (FinProg × List BOp × List ℕ) × List BOp × ℕ => idxSender x.2.2) :=
      Primrec.nat_add.comp (Primrec.const 5) (Primrec.snd.comp Primrec.snd)
    have hSw : Primrec (fun x : (FinProg × List BOp × List ℕ) × List BOp × ℕ =>
        x.1.2.2[x.2.2]?.getD 0) :=
      getElemD_primrec (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    exact bXor_primrec.comp (hnIn.pair ((Primrec.fst.comp Primrec.snd).pair (hS.pair hSw)))
  · exact bAnd_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.const idxReady).pair (Primrec.snd.comp Primrec.snd))))

private theorem slpAddr_primrec : Primrec₂ slpAddr := by
  have hBody : Primrec (fun x : (FinProg × List BOp) × List BOp × ℕ =>
      bOrList (memCount x.1.1 + 2 * x.1.1.nRegs) x.2.1
        ((List.range x.1.1.code.length).filterMap fun l =>
          match x.1.1.prog l with
          | .inc a _ => if a == x.2.2 then some (idxPc x.1.1 l) else none
          | .dec a _ _ => if a == x.2.2 then some (idxPc x.1.1 l) else none
          | .halt => none)) := by
    have hnIn : Primrec (fun x : (FinProg × List BOp) × List BOp × ℕ =>
        memCount x.1.1 + 2 * x.1.1.nRegs) :=
      nIn_finProg_primrec.comp (Primrec.fst.comp Primrec.fst)
    have hP : Primrec (fun x : (FinProg × List BOp) × List BOp × ℕ => x.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hls : Primrec (fun x : (FinProg × List BOp) × List BOp × ℕ =>
        (List.range x.1.1.code.length).filterMap fun l =>
          match x.1.1.prog l with
          | .inc a _ => if a == x.2.2 then some (idxPc x.1.1 l) else none
          | .dec a _ _ => if a == x.2.2 then some (idxPc x.1.1 l) else none
          | .halt => none) := by
      refine listFilterMap_primrec (Primrec.list_range.comp (Primrec.list_length.comp
        (finProg_code_primrec.comp hP))) ?_
      have hidx : Primrec (fun y : ((FinProg × List BOp) × List BOp × ℕ) × ℕ => idxPc y.1.1.1 y.2) :=
        Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
          (Primrec.nat_mul.comp (Primrec.const 3) (finProg_nRegs_primrec.comp (hP.comp Primrec.fst))))
          Primrec.snd
      have hmatch := instrCases_primrec
        (f := fun y : ((FinProg × List BOp) × List BOp × ℕ) × ℕ => y.1.1.1.prog y.2)
        (finProg_prog_primrec.comp (hP.comp Primrec.fst) Primrec.snd)
        (Primrec.const (none : Option ℕ))
        (ifBool_primrec
          (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.option_some.comp (hidx.comp Primrec.fst))
          (Primrec.const none)).to₂
        (ifBool_primrec
          (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.option_some.comp (hidx.comp Primrec.fst))
          (Primrec.const none)).to₂
      exact hmatch.to₂.of_eq fun x l => by cases x.1.1.prog l <;> rfl
    exact bOrList_primrec.comp (hnIn.pair ((Primrec.fst.comp Primrec.snd).pair hls))
  exact (buildMap_primrec (α := FinProg × List BOp) (σ := ℕ)
    (ops := fun t : FinProg × List BOp => t.2)
    (m := fun t : FinProg × List BOp => t.1.nRegs)
    (f := fun t ops r =>
      bOrList (memCount t.1 + 2 * t.1.nRegs) ops
        ((List.range t.1.code.length).filterMap fun l =>
          match t.1.prog l with
          | .inc a _ => if a == r then some (idxPc t.1 l) else none
          | .dec a _ _ => if a == r then some (idxPc t.1 l) else none
          | .halt => none))
    (Primrec.snd : Primrec (fun t : FinProg × List BOp => t.2))
    (finProg_nRegs_primrec.comp Primrec.fst) hBody).to₂

private theorem slpInc_primrec : Primrec₂ slpInc := by
  unfold slpInc
  have hnIn : Primrec (fun t : FinProg × List BOp => memCount t.1 + 2 * t.1.nRegs) :=
    nIn_finProg_primrec.comp Primrec.fst
  have hls : Primrec (fun t : FinProg × List BOp =>
      (List.range t.1.code.length).filterMap fun l =>
        match t.1.prog l with | .inc _ _ => some (idxPc t.1 l) | _ => none) := by
    refine listFilterMap_primrec (Primrec.list_range.comp (Primrec.list_length.comp
      (finProg_code_primrec.comp Primrec.fst))) ?_
    have hidx : Primrec (fun y : (FinProg × List BOp) × ℕ => idxPc y.1.1 y.2) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
        (Primrec.nat_mul.comp (Primrec.const 3) (finProg_nRegs_primrec.comp (Primrec.fst.comp Primrec.fst))))
        Primrec.snd
    have hmatch := instrCases_primrec
      (f := fun y : (FinProg × List BOp) × ℕ => y.1.1.prog y.2)
      (finProg_prog_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const (none : Option ℕ))
      (Primrec.option_some.comp (hidx.comp Primrec.fst)).to₂
      (Primrec.const (none : Option ℕ)).to₂
    exact hmatch.to₂.of_eq fun t l => by cases t.1.prog l <;> rfl
  exact (bOrList_primrec.comp (hnIn.pair (Primrec.snd.pair hls))).to₂

private theorem slpDec_primrec : Primrec₂ slpDec := by
  unfold slpDec
  have hnIn : Primrec (fun t : FinProg × List BOp => memCount t.1 + 2 * t.1.nRegs) :=
    nIn_finProg_primrec.comp Primrec.fst
  have hls : Primrec (fun t : FinProg × List BOp =>
      (List.range t.1.code.length).filterMap fun l =>
        match t.1.prog l with | .dec _ _ _ => some (idxPc t.1 l) | _ => none) := by
    refine listFilterMap_primrec (Primrec.list_range.comp (Primrec.list_length.comp
      (finProg_code_primrec.comp Primrec.fst))) ?_
    have hidx : Primrec (fun y : (FinProg × List BOp) × ℕ => idxPc y.1.1 y.2) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
        (Primrec.nat_mul.comp (Primrec.const 3) (finProg_nRegs_primrec.comp (Primrec.fst.comp Primrec.fst))))
        Primrec.snd
    have hmatch := instrCases_primrec
      (f := fun y : (FinProg × List BOp) × ℕ => y.1.1.prog y.2)
      (finProg_prog_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const (none : Option ℕ))
      (Primrec.const (none : Option ℕ)).to₂
      (Primrec.option_some.comp (hidx.comp Primrec.fst)).to₂
    exact hmatch.to₂.of_eq fun t l => by cases t.1.prog l <;> rfl
  exact (bOrList_primrec.comp (hnIn.pair (Primrec.snd.pair hls))).to₂

private theorem slpAddrSw_primrec :
    Primrec (fun t : FinProg × List BOp × List ℕ × List ℕ =>
      slpAddrSw t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold slpAddrSw
  have hnIn : Primrec (fun t : FinProg × List BOp × List ℕ × List ℕ =>
      memCount t.1 + 2 * t.1.nRegs) := nIn_finProg_primrec.comp Primrec.fst
  have hrAS : Primrec (fun t : FinProg × List BOp × List ℕ × List ℕ =>
      buildMap t.2.1 t.1.nRegs fun ops r =>
        bAnd (memCount t.1 + 2 * t.1.nRegs) ops (t.2.2.1[r]?.getD 0) (t.2.2.2[r]?.getD 0)) :=
    buildMap_primrec (Primrec.fst.comp Primrec.snd) (finProg_nRegs_primrec.comp Primrec.fst)
      (bAnd_primrec.comp ((hnIn.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
        ((getElemD_primrec (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd) (Primrec.const 0)).pair
         (getElemD_primrec (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd) (Primrec.const 0))))))
  exact primrec_let _ (fun w : (FinProg × List BOp × List ℕ × List ℕ) × (List BOp × List ℕ) =>
      bOrList (memCount w.1.1 + 2 * w.1.1.nRegs) w.2.1 w.2.2)
    hrAS (bOrList_primrec.comp ((hnIn.comp Primrec.fst).pair Primrec.snd))

-- Linear-size step wrapper for straight-line wire sequences.
private theorem slpPhases_step1_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ =>
      let nIn := t.1; let ops := t.2.1; let addrSwW := t.2.2
      let rPh0 := bNor nIn ops idxPh1 idxPh2
      let rS1 := bAnd nIn rPh0.1 rPh0.2 addrSwW
      let rS2 := bAnd nIn rS1.1 idxPh1 addrSwW
      let rS3 := bAnd nIn rS2.1 idxPh2 addrSwW
      let rNAddrSw := bNot nIn rS3.1 addrSwW
      (rNAddrSw.1, rS1.2, rS2.2, rS3.2, rNAddrSw.2)) := by
  refine primrec_let (fun t : ℕ × List BOp × ℕ => bNor t.1 t.2.1 idxPh1 idxPh2)
    (fun a => let rS1 := bAnd a.1.1 a.2.1 a.2.2 a.1.2.2; let rS2 := bAnd a.1.1 rS1.1 idxPh1 a.1.2.2;
      let rS3 := bAnd a.1.1 rS2.1 idxPh2 a.1.2.2; let rN := bNot a.1.1 rS3.1 a.1.2.2;
      (rN.1, rS1.2, rS2.2, rS3.2, rN.2))
    (bNor_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.const idxPh1).pair (Primrec.const idxPh2))))) ?_
  refine primrec_let (fun a : (ℕ × List BOp × ℕ) × (List BOp × ℕ) => bAnd a.1.1 a.2.1 a.2.2 a.1.2.2)
    (fun a => let rS2 := bAnd a.1.1.1 a.2.1 idxPh1 a.1.1.2.2;
      let rS3 := bAnd a.1.1.1 rS2.1 idxPh2 a.1.1.2.2; let rN := bNot a.1.1.1 rS3.1 a.1.1.2.2;
      (rN.1, a.2.2, rS2.2, rS3.2, rN.2))
    (bAnd_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))) ?_
  refine primrec_let (fun a : ((ℕ × List BOp × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1 a.2.1 idxPh1 a.1.1.2.2)
    (fun a => let rS3 := bAnd a.1.1.1.1 a.2.1 idxPh2 a.1.1.1.2.2; let rN := bNot a.1.1.1.1 rS3.1 a.1.1.1.2.2;
      (rN.1, a.1.2.2, a.2.2, rS3.2, rN.2))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.const idxPh1).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))) ?_
  refine primrec_let (fun a : (((ℕ × List BOp × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1.1 a.2.1 idxPh2 a.1.1.1.2.2)
    (fun a => let rN := bNot a.1.1.1.1.1 a.2.1 a.1.1.1.1.2.2;
      (rN.1, a.1.1.2.2, a.1.2.2, a.2.2, rN.2))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.const idxPh2).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))) ?_
  refine primrec_let (fun a : ((((ℕ × List BOp × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bNot a.1.1.1.1.1 a.2.1 a.1.1.1.1.2.2)
    (fun a => (a.2.1, a.1.1.1.2.2, a.1.1.2.2, a.1.2.2, a.2.2))
    (bNot_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))) ?_
  exact (Primrec.fst.comp Primrec.snd).pair
    ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))))

private theorem slpPhases_step2_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ =>
      let nIn := t.1; let ops := t.2.1; let s1 := t.2.2.1; let s2 := t.2.2.2.1
      let s3 := t.2.2.2.2.1; let nAS := t.2.2.2.2.2
      let rKeep1 := bAnd nIn ops idxPh1 nAS
      let rOr1 := bOr nIn rKeep1.1 s1 rKeep1.2
      let rNewPh1 := bAnd nIn rOr1.1 idxReady rOr1.2
      let rKeep2 := bAnd nIn rNewPh1.1 idxPh2 nAS
      let rOr2 := bOr nIn rKeep2.1 s2 rKeep2.2
      let rNewPh2 := bAnd nIn rOr2.1 idxReady rOr2.2
      (rNewPh2.1, s1, s2, s3, rNewPh1.2, rNewPh2.2)) := by
  have h1 : Primrec (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ =>
      let rKeep1 := bAnd t.1 t.2.1 idxPh1 t.2.2.2.2.2
      let rOr1 := bOr t.1 rKeep1.1 t.2.2.1 rKeep1.2
      bAnd t.1 rOr1.1 idxReady rOr1.2) := by
    refine primrec_let (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ => bAnd t.1 t.2.1 idxPh1 t.2.2.2.2.2)
      (fun a => let rOr1 := bOr a.1.1 a.2.1 a.1.2.2.1 a.2.2; bAnd a.1.1 rOr1.1 idxReady rOr1.2)
      (bAnd_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.const idxPh1).pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))) ?_
    refine primrec_let (fun a : (ℕ × List BOp × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
        bOr a.1.1 a.2.1 a.1.2.2.1 a.2.2)
      (fun a => bAnd a.1.1.1 a.2.1 idxReady a.2.2)
      (bOr_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.snd))))) ?_
    exact bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.const idxReady).pair (Primrec.snd.comp Primrec.snd))))
  refine primrec_let _ (fun a : (ℕ × List BOp × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
      let rKeep2 := bAnd a.1.1 a.2.1 idxPh2 a.1.2.2.2.2.2
      let rOr2 := bOr a.1.1 rKeep2.1 a.1.2.2.2.1 rKeep2.2
      let rNewPh2 := bAnd a.1.1 rOr2.1 idxReady rOr2.2
      (rNewPh2.1, a.1.2.2.1, a.1.2.2.2.1, a.1.2.2.2.2.1, a.2.2, rNewPh2.2)) h1 ?_
  refine primrec_let (fun a : (ℕ × List BOp × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
      bAnd a.1.1 a.2.1 idxPh2 a.1.2.2.2.2.2)
    (fun a => let rOr2 := bOr a.1.1.1 a.2.1 a.1.1.2.2.2.1 a.2.2;
      let rNewPh2 := bAnd a.1.1.1 rOr2.1 idxReady rOr2.2;
      (rNewPh2.1, a.1.1.2.2.1, a.1.1.2.2.2.1, a.1.1.2.2.2.2.1, a.1.2.2, rNewPh2.2))
    (bAnd_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.const idxPh2).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))))) ?_
  refine primrec_let (fun a : ((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bOr a.1.1.1 a.2.1 a.1.1.2.2.2.1 a.2.2)
    (fun a => let rNewPh2 := bAnd a.1.1.1.1 a.2.1 idxReady a.2.2;
      (rNewPh2.1, a.1.1.1.2.2.1, a.1.1.1.2.2.2.1, a.1.1.1.2.2.2.2.1, a.1.1.2.2, rNewPh2.2))
    (bOr_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).pair
        (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun a : (((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1.1 a.2.1 idxReady a.2.2)
    (fun a => (a.2.1, a.1.1.1.1.2.2.1, a.1.1.1.1.2.2.2.1, a.1.1.1.1.2.2.2.2.1, a.1.1.1.2.2, a.2.2))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.const idxReady).pair (Primrec.snd.comp Primrec.snd))))) ?_
  have hbase : Primrec (fun a : ((((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      a.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact (Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hbase))).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hbase)))).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hbase))))).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
            (Primrec.snd.comp Primrec.snd)))))

private theorem slpPhases_step3_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ =>
      let nIn := t.1; let ops := t.2.1; let s1 := t.2.2.1; let s2 := t.2.2.2.1
      let s3 := t.2.2.2.2.1; let newPh1 := t.2.2.2.2.2.1; let newPh2 := t.2.2.2.2.2.2
      let rNewJust := bAnd nIn ops idxReady s1
      let rMuxTZ := bMux nIn rNewJust.1 s2 idxJust idxTookZero
      let rNewTZ := bAnd nIn rMuxTZ.1 idxReady rMuxTZ.2
      let rOne := bConst1 nIn rNewTZ.1
      let rZero := bConst0 nIn rOne.1
      (⟨rZero.1, s2, s3, newPh1, newPh2, rNewJust.2, rNewTZ.2, rOne.2, rZero.2⟩ : PhaseWires)) := by
  refine primrec_let (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ => bAnd t.1 t.2.1 idxReady t.2.2.1)
    (fun a => let rMux := bMux a.1.1 a.2.1 a.1.2.2.2.1 idxJust idxTookZero
      let rTZ := bAnd a.1.1 rMux.1 idxReady rMux.2
      let rOne := bConst1 a.1.1 rTZ.1; let rZero := bConst0 a.1.1 rOne.1
      (⟨rZero.1, a.1.2.2.2.1, a.1.2.2.2.2.1, a.1.2.2.2.2.2.1, a.1.2.2.2.2.2.2, a.2.2, rTZ.2, rOne.2, rZero.2⟩ : PhaseWires))
    (bAnd_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.const idxReady).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))) ?_
  refine primrec_let (fun a : (ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
      bMux a.1.1 a.2.1 a.1.2.2.2.1 idxJust idxTookZero)
    (fun a => let rTZ := bAnd a.1.1.1 a.2.1 idxReady a.2.2
      let rOne := bConst1 a.1.1.1 rTZ.1; let rZero := bConst0 a.1.1.1 rOne.1
      (⟨rZero.1, a.1.1.2.2.2.1, a.1.1.2.2.2.2.1, a.1.1.2.2.2.2.2.1, a.1.1.2.2.2.2.2.2, a.1.2.2, rTZ.2, rOne.2, rZero.2⟩ : PhaseWires))
    (bMux_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
        ((Primrec.const idxJust).pair (Primrec.const idxTookZero)))))) ?_
  refine primrec_let (fun a : ((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1 a.2.1 idxReady a.2.2)
    (fun a => let rOne := bConst1 a.1.1.1.1 a.2.1; let rZero := bConst0 a.1.1.1.1 rOne.1
      (⟨rZero.1, a.1.1.1.2.2.2.1, a.1.1.1.2.2.2.2.1, a.1.1.1.2.2.2.2.2.1, a.1.1.1.2.2.2.2.2.2, a.1.1.2.2, a.2.2, rOne.2, rZero.2⟩ : PhaseWires))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.const idxReady).pair (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun a : (((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bConst1 a.1.1.1.1 a.2.1)
    (fun a => let rZero := bConst0 a.1.1.1.1.1 a.2.1
      (⟨rZero.1, a.1.1.1.1.2.2.2.1, a.1.1.1.1.2.2.2.2.1, a.1.1.1.1.2.2.2.2.2.1, a.1.1.1.1.2.2.2.2.2.2, a.1.1.1.2.2, a.1.2.2, a.2.2, rZero.2⟩ : PhaseWires))
    (bConst1_primrec.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp Primrec.snd)) ?_
  refine primrec_let (fun a : ((((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bConst0 a.1.1.1.1.1 a.2.1)
    (fun a => (⟨a.2.1, a.1.1.1.1.1.2.2.2.1, a.1.1.1.1.1.2.2.2.2.1, a.1.1.1.1.1.2.2.2.2.2.1, a.1.1.1.1.1.2.2.2.2.2.2,
      a.1.1.1.1.2.2, a.1.1.2.2, a.1.2.2, a.2.2⟩ : PhaseWires))
    (bConst0_primrec.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.fst.comp Primrec.snd)) ?_
  have hb : Primrec (fun a : (((((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      a.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact phaseWiresOf_primrec.comp
    ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hb)))).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hb))))).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hb)))))).pair
            ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hb)))))).pair
              ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).pair
                ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
                  ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
                    (Primrec.snd.comp Primrec.snd)))))))))

private theorem slpPhases_primrec :
    Primrec (fun t : FinProg × List BOp × ℕ => slpPhases t.1 t.2.1 t.2.2) := by
  have hnIn : Primrec (fun t : FinProg × List BOp × ℕ => memCount t.1 + 2 * t.1.nRegs) :=
    nIn_finProg_primrec.comp Primrec.fst
  have h1 := slpPhases_step1_primrec.comp (hnIn.pair Primrec.snd)
  have h2 := slpPhases_step2_primrec.comp (hnIn.pair h1)
  have h3 := slpPhases_step3_primrec.comp (hnIn.pair h2)
  exact h3.of_eq fun _ => rfl

private theorem slpQ_body1_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      let nIn := t.1; let ops := t.2.1; let s2W := t.2.2.1; let addrR := t.2.2.2.1
      let isIncW := t.2.2.2.2.1; let decPos := t.2.2.2.2.2.1; let swR := t.2.2.2.2.2.2.1
      let q1 := t.2.2.2.2.2.2.2.1; let q3 := t.2.2.2.2.2.2.2.2.1; let nReady := t.2.2.2.2.2.2.2.2.2
      let rS2r := bAnd nIn ops s2W addrR
      let rC1 := bAnd nIn rS2r.1 rS2r.2 isIncW
      let rC3 := bAnd nIn rC1.1 rS2r.2 decPos
      let rNSw := bNot nIn rC3.1 swR
      let rK1 := bAnd nIn rNSw.1 rNSw.2 q1
      let rK3 := bAnd nIn rK1.1 rNSw.2 q3
      (rK3.1, rC1.2, rC3.2, rK1.2, rK3.2, nReady)) := by
  refine primrec_let (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      bAnd t.1 t.2.1 t.2.2.1 t.2.2.2.1)
    (fun a => let rC1 := bAnd a.1.1 a.2.1 a.2.2 a.1.2.2.2.2.1
      let rC3 := bAnd a.1.1 rC1.1 a.2.2 a.1.2.2.2.2.2.1
      let rNSw := bNot a.1.1 rC3.1 a.1.2.2.2.2.2.2.1
      let rK1 := bAnd a.1.1 rNSw.1 rNSw.2 a.1.2.2.2.2.2.2.2.1
      let rK3 := bAnd a.1.1 rK1.1 rNSw.2 a.1.2.2.2.2.2.2.2.2.1
      (rK3.1, rC1.2, rC3.2, rK1.2, rK3.2, a.1.2.2.2.2.2.2.2.2.2))
    (bAnd_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))) ?_
  refine primrec_let (fun a : (ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
      bAnd a.1.1 a.2.1 a.2.2 a.1.2.2.2.2.1)
    (fun a => let rC3 := bAnd a.1.1.1 a.2.1 a.1.2.2 a.1.1.2.2.2.2.2.1
      let rNSw := bNot a.1.1.1 rC3.1 a.1.1.2.2.2.2.2.2.1
      let rK1 := bAnd a.1.1.1 rNSw.1 rNSw.2 a.1.1.2.2.2.2.2.2.2.1
      let rK3 := bAnd a.1.1.1 rK1.1 rNSw.2 a.1.1.2.2.2.2.2.2.2.2.1
      (rK3.1, a.2.2, rC3.2, rK1.2, rK3.2, a.1.1.2.2.2.2.2.2.2.2.2))
    (bAnd_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))))) ?_
  refine primrec_let (fun a : ((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1 a.2.1 a.1.2.2 a.1.1.2.2.2.2.2.1)
    (fun a => let rNSw := bNot a.1.1.1.1 a.2.1 a.1.1.1.2.2.2.2.2.2.1
      let rK1 := bAnd a.1.1.1.1 rNSw.1 rNSw.2 a.1.1.1.2.2.2.2.2.2.2.1
      let rK3 := bAnd a.1.1.1.1 rK1.1 rNSw.2 a.1.1.1.2.2.2.2.2.2.2.2.1
      (rK3.1, a.1.2.2, a.2.2, rK1.2, rK3.2, a.1.1.1.2.2.2.2.2.2.2.2.2))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))))))) ?_
  refine primrec_let (fun a : (((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bNot a.1.1.1.1 a.2.1 a.1.1.1.2.2.2.2.2.2.1)
    (fun a => let rK1 := bAnd a.1.1.1.1.1 a.2.1 a.2.2 a.1.1.1.1.2.2.2.2.2.2.2.1
      let rK3 := bAnd a.1.1.1.1.1 rK1.1 a.2.2 a.1.1.1.1.2.2.2.2.2.2.2.2.1
      (rK3.1, a.1.1.2.2, a.1.2.2, rK1.2, rK3.2, a.1.1.1.1.2.2.2.2.2.2.2.2.2))
    (bNot_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))))))) ?_
  refine primrec_let (fun a : ((((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1.1.1 a.2.1 a.2.2 a.1.1.1.1.2.2.2.2.2.2.2.1)
    (fun a => let rK3 := bAnd a.1.1.1.1.1.1 a.2.1 a.1.2.2 a.1.1.1.1.1.2.2.2.2.2.2.2.2.1
      (rK3.1, a.1.1.1.2.2, a.1.1.2.2, a.2.2, rK3.2, a.1.1.1.1.1.2.2.2.2.2.2.2.2.2))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp Primrec.snd).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))))))))))) ?_
  refine primrec_let (fun a : (((((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1.1.1.1 a.2.1 a.1.2.2 a.1.1.1.1.1.2.2.2.2.2.2.2.2.1)
    (fun a => (a.2.1, a.1.1.1.1.2.2, a.1.1.1.2.2, a.1.2.2, a.2.2, a.1.1.1.1.1.1.2.2.2.2.2.2.2.2.2))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))))))))))))) ?_
  have hb : Primrec (fun a : ((((((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      a.1.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  exact (Primrec.fst.comp Primrec.snd).pair
    ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).pair
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.snd).pair
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hb)))))))))))))

private theorem slpQ_body2_primrec :
    Primrec (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ =>
      let nIn := t.1; let ops := t.2.1; let c1 := t.2.2.1; let c3 := t.2.2.2.1
      let k1 := t.2.2.2.2.1; let k3 := t.2.2.2.2.2.1; let nReady := t.2.2.2.2.2.2
      let rO1 := bOr nIn ops k1 c1
      let rNQ1 := bOr nIn rO1.1 nReady rO1.2
      let rO3 := bOr nIn rNQ1.1 k3 c3
      let rNQ3 := bAnd nIn rO3.1 idxReady rO3.2
      let rNQ2 := bNor nIn rNQ3.1 rNQ1.2 rNQ3.2
      (rNQ2.1, (rNQ1.2, rNQ3.2, rNQ2.2))) := by
  refine primrec_let (fun t : ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ => bOr t.1 t.2.1 t.2.2.2.2.1 t.2.2.1)
    (fun a => let rNQ1 := bOr a.1.1 a.2.1 a.1.2.2.2.2.2.2 a.2.2
      let rO3 := bOr a.1.1 rNQ1.1 a.1.2.2.2.2.2.1 a.1.2.2.2.1
      let rNQ3 := bAnd a.1.1 rO3.1 idxReady rO3.2
      let rNQ2 := bNor a.1.1 rNQ3.1 rNQ1.2 rNQ3.2
      (rNQ2.1, (rNQ1.2, rNQ3.2, rNQ2.2)))
    (bOr_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))) ?_
  refine primrec_let (fun a : (ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
      bOr a.1.1 a.2.1 a.1.2.2.2.2.2.2 a.2.2)
    (fun a => let rO3 := bOr a.1.1.1 a.2.1 a.1.1.2.2.2.2.2.1 a.1.1.2.2.2.1
      let rNQ3 := bAnd a.1.1.1 rO3.1 idxReady rO3.2
      let rNQ2 := bNor a.1.1.1 rNQ3.1 a.2.2 rNQ3.2
      (rNQ2.1, (a.2.2, rNQ3.2, rNQ2.2)))
    (bOr_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).pair
        (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun a : ((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bOr a.1.1.1 a.2.1 a.1.1.2.2.2.2.2.1 a.1.1.2.2.2.1)
    (fun a => let rNQ3 := bAnd a.1.1.1.1 a.2.1 idxReady a.2.2
      let rNQ2 := bNor a.1.1.1.1 rNQ3.1 a.1.2.2 rNQ3.2
      (rNQ2.1, (a.1.2.2, rNQ3.2, rNQ2.2)))
    (bOr_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))))) ?_
  refine primrec_let (fun a : (((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bAnd a.1.1.1.1 a.2.1 idxReady a.2.2)
    (fun a => let rNQ2 := bNor a.1.1.1.1.1 a.2.1 a.1.1.2.2 a.2.2
      (rNQ2.1, (a.1.1.2.2, a.2.2, rNQ2.2)))
    (bAnd_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.const idxReady).pair (Primrec.snd.comp Primrec.snd))))) ?_
  refine primrec_let (fun a : ((((ℕ × List BOp × ℕ × ℕ × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      bNor a.1.1.1.1.1 a.2.1 a.1.1.2.2 a.2.2)
    (fun a => (a.2.1, (a.1.1.1.2.2, a.1.2.2, a.2.2)))
    (bNor_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.snd))))) ?_
  exact (Primrec.fst.comp Primrec.snd).pair
    ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd)))

private theorem slpQ_primrec :
    Primrec (fun t : FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ =>
      slpQ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2) := by
  unfold slpQ
  have hPre : Primrec (fun t : FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ =>
      let nIn := memCount t.1 + 2 * t.1.nRegs
      let rNJust := bNot nIn t.2.1 idxJust
      let rDecPos := bAnd nIn rNJust.1 t.2.2.2.2.1 rNJust.2
      let rNReady := bNot nIn rDecPos.1 idxReady
      (rNReady.1, rDecPos.2, rNReady.2)) := by
    refine primrec_let (fun t : FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ =>
        bNot (memCount t.1 + 2 * t.1.nRegs) t.2.1 idxJust)
      (fun a => let rDP := bAnd (memCount a.1.1 + 2 * a.1.1.nRegs) a.2.1 a.1.2.2.2.2.1 a.2.2
        let rNR := bNot (memCount a.1.1 + 2 * a.1.1.nRegs) rDP.1 idxReady
        (rNR.1, rDP.2, rNR.2))
      (bNot_primrec.comp ((nIn_finProg_primrec.comp Primrec.fst).pair
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.const idxJust)))) ?_
    refine primrec_let (fun a : (FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ) =>
        bAnd (memCount a.1.1 + 2 * a.1.1.nRegs) a.2.1 a.1.2.2.2.2.1 a.2.2)
      (fun a => let rNR := bNot (memCount a.1.1.1 + 2 * a.1.1.1.nRegs) a.2.1 idxReady
        (rNR.1, a.2.2, rNR.2))
      (bAnd_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
            (Primrec.snd.comp Primrec.snd))))) ?_
    refine primrec_let (fun a : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
        bNot (memCount a.1.1.1 + 2 * a.1.1.1.nRegs) a.2.1 idxReady)
      (fun a => (a.2.1, a.1.2.2, a.2.2))
      (bNot_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.const idxReady)))) ?_
    exact (Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))
  refine primrec_let _ (fun a : (FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ) =>
      buildMap a.2.1 a.1.1.nRegs fun ops r =>
        let nIn := memCount a.1.1 + 2 * a.1.1.nRegs
        let b1 :=
          let rS2r := bAnd nIn ops a.1.2.2.1 (a.1.2.2.2.2.2.1[r]?.getD 0)
          let rC1 := bAnd nIn rS2r.1 rS2r.2 a.1.2.2.2.1
          let rC3 := bAnd nIn rC1.1 rS2r.2 a.2.2.1
          let rNSw := bNot nIn rC3.1 (a.1.2.2.2.2.2.2[r]?.getD 0)
          let rK1 := bAnd nIn rNSw.1 rNSw.2 (idxQ1 a.1.1 r)
          let rK3 := bAnd nIn rK1.1 rNSw.2 (idxQ3 a.1.1 r)
          (rK3.1, rC1.2, rC3.2, rK1.2, rK3.2, a.2.2.2)
        let rO1 := bOr nIn b1.1 b1.2.2.2.1 b1.2.1
        let rNQ1 := bOr nIn rO1.1 b1.2.2.2.2.2 rO1.2
        let rO3 := bOr nIn rNQ1.1 b1.2.2.2.2.1 b1.2.2.1
        let rNQ3 := bAnd nIn rO3.1 idxReady rO3.2
        let rNQ2 := bNor nIn rNQ3.1 rNQ1.2 rNQ3.2
        (rNQ2.1, (rNQ1.2, rNQ3.2, rNQ2.2))) hPre ?_
  refine buildMap_primrec (Primrec.fst.comp Primrec.snd)
    (finProg_nRegs_primrec.comp (Primrec.fst.comp Primrec.fst)) ?_
  have hP : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnIn : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ =>
      memCount x.1.1.1 + 2 * x.1.1.1.nRegs) := nIn_finProg_primrec.comp hP
  have hOps : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hS2W : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => x.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hIncW : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => x.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have hDP : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => x.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hNR : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => x.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hAddrR := getElemD_primrec
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
    hr (Primrec.const 0)
  have hSwR := getElemD_primrec
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
    hr (Primrec.const 0)
  have hQ1 : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => idxQ1 x.1.1.1 x.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5) (finProg_nRegs_primrec.comp hP)) hr
  have hQ3 : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ × List ℕ × List ℕ) × (List BOp × ℕ × ℕ)) × List BOp × ℕ => idxQ3 x.1.1.1 x.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp (Primrec.const 2) (finProg_nRegs_primrec.comp hP))) hr
  have hb1 := slpQ_body1_primrec.comp
    (hnIn.pair (hOps.pair (hS2W.pair (hAddrR.pair (hIncW.pair (hDP.pair (hSwR.pair (hQ1.pair (hQ3.pair hNR)))))))))
  exact slpQ_body2_primrec.comp (hnIn.pair hb1)

private theorem slpPc_primrec :
    Primrec (fun t : FinProg × List BOp × ℕ × ℕ × ℕ =>
      slpPc t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  unfold slpPc
  have hNTZ : Primrec (fun t : FinProg × List BOp × ℕ × ℕ × ℕ =>
      bNot (memCount t.1 + 2 * t.1.nRegs) t.2.1 idxTookZero) :=
    bNot_primrec.comp ((nIn_finProg_primrec.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.const idxTookZero)))
  refine primrec_let _ (fun a : (FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ) =>
      buildMap a.2.1 a.1.1.code.length fun ops k =>
        let nIn := memCount a.1.1 + 2 * a.1.1.nRegs
        let rJumps := buildMap ops a.1.1.code.length fun ops' l =>
          match a.1.1.prog l with
          | .halt => (ops', a.1.2.2.2.2)
          | .inc _ next => (ops', if next == k then idxPc a.1.1 l else a.1.2.2.2.2)
          | .dec _ sp sz =>
            if sp == k && sz == k then (ops', idxPc a.1.1 l)
            else if sp == k then bAnd nIn ops' (idxPc a.1.1 l) a.2.2
            else if sz == k then bAnd nIn ops' (idxPc a.1.1 l) idxTookZero
            else (ops', a.1.2.2.2.2)
        let rJumpK := bOrList nIn rJumps.1 rJumps.2
        let rReadyPc := bMux nIn rJumpK.1 a.1.2.2.1 rJumpK.2 (idxPc a.1.1 k)
        let initBit := if k == a.1.1.entry then a.1.2.2.2.1 else a.1.2.2.2.2
        bMux nIn rReadyPc.1 idxReady rReadyPc.2 initBit) hNTZ ?_
  refine buildMap_primrec (Primrec.fst.comp Primrec.snd)
    (Primrec.list_length.comp (finProg_code_primrec.comp (Primrec.fst.comp Primrec.fst))) ?_
  have hJumps : Primrec (fun x : ((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ =>
      buildMap x.2.1 x.1.1.1.code.length fun ops' l =>
        match x.1.1.1.prog l with
        | .halt => (ops', x.1.1.2.2.2.2)
        | .inc _ next => (ops', if next == x.2.2 then idxPc x.1.1.1 l else x.1.1.2.2.2.2)
        | .dec _ sp sz =>
          if sp == x.2.2 && sz == x.2.2 then (ops', idxPc x.1.1.1 l)
          else if sp == x.2.2 then bAnd (memCount x.1.1.1 + 2 * x.1.1.1.nRegs) ops' (idxPc x.1.1.1 l) x.1.2.2
          else if sz == x.2.2 then bAnd (memCount x.1.1.1 + 2 * x.1.1.1.nRegs) ops' (idxPc x.1.1.1 l) idxTookZero
          else (ops', x.1.1.2.2.2.2)) := by
    refine buildMap_primrec (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (finProg_code_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))) ?_
    have hP : Primrec (fun y : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ =>
        y.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hK : Primrec (fun y : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ =>
        y.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hZeroW : Primrec (fun y : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ =>
        y.1.1.1.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
    have hNTZW : Primrec (fun y : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ =>
        y.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hOps' : Primrec (fun y : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ =>
        y.2.1) := Primrec.fst.comp Primrec.snd
    have hIdxL : Primrec (fun y : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ =>
        idxPc y.1.1.1.1 y.2.2) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
        (Primrec.nat_mul.comp (Primrec.const 3) (finProg_nRegs_primrec.comp hP)))
        (Primrec.snd.comp Primrec.snd)
    have hmatch := instrCases_primrec
      (f := fun y : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ =>
        y.1.1.1.1.prog y.2.2)
      (finProg_prog_primrec.comp hP (Primrec.snd.comp Primrec.snd))
      (hOps'.pair hZeroW)
      ((hOps'.comp Primrec.fst).pair
        (ifBool_primrec
          (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (hK.comp Primrec.fst))
          (hIdxL.comp Primrec.fst)
          (hZeroW.comp Primrec.fst))).to₂
      (by
        have hsp : Primrec (fun z : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ) × ℕ × ℕ × ℕ =>
            z.2.2.1 == z.1.1.2.2) :=
          Primrec.beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (hK.comp Primrec.fst)
        have hsz : Primrec (fun z : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ) × ℕ × ℕ × ℕ =>
            z.2.2.2 == z.1.1.2.2) :=
          Primrec.beq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (hK.comp Primrec.fst)
        have hboth : Primrec (fun z : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ) × ℕ × ℕ × ℕ =>
            (z.2.2.1 == z.1.1.2.2) && (z.2.2.2 == z.1.1.2.2)) :=
          (PrimrecPred.and (Primrec.eq.comp hsp (Primrec.const true))
            (Primrec.eq.comp hsz (Primrec.const true))).decide.of_eq fun z => by
              cases (z.2.2.1 == z.1.1.2.2) <;> cases (z.2.2.2 == z.1.1.2.2) <;> rfl
        have hnIn : Primrec (fun z : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × List BOp × ℕ) × ℕ × ℕ × ℕ =>
            memCount z.1.1.1.1.1 + 2 * z.1.1.1.1.1.nRegs) :=
          nIn_finProg_primrec.comp (hP.comp Primrec.fst)
        have hAndSp := bAnd_primrec.comp (hnIn.pair ((hOps'.comp Primrec.fst).pair
          ((hIdxL.comp Primrec.fst).pair (hNTZW.comp Primrec.fst))))
        have hAndSz := bAnd_primrec.comp (hnIn.pair ((hOps'.comp Primrec.fst).pair
          ((hIdxL.comp Primrec.fst).pair (Primrec.const idxTookZero))))
        exact (ifBool_primrec hboth
          ((hOps'.comp Primrec.fst).pair (hIdxL.comp Primrec.fst))
          (ifBool_primrec hsp hAndSp
            (ifBool_primrec hsz hAndSz ((hOps'.comp Primrec.fst).pair (hZeroW.comp Primrec.fst))))).to₂)
    exact hmatch.of_eq fun y => by cases y.1.1.1.1.prog y.2.2 <;> rfl
  refine primrec_let _ (fun w : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ) =>
      let nIn := memCount w.1.1.1.1 + 2 * w.1.1.1.1.nRegs
      let rJumpK := bOrList nIn w.2.1 w.2.2
      let rReadyPc := bMux nIn rJumpK.1 w.1.1.1.2.2.1 rJumpK.2 (idxPc w.1.1.1.1 w.1.2.2)
      let initBit := if w.1.2.2 == w.1.1.1.1.entry then w.1.1.1.2.2.2.1 else w.1.1.1.2.2.2.2
      bMux nIn rReadyPc.1 idxReady rReadyPc.2 initBit) hJumps ?_
  refine primrec_let (fun w : (((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ) =>
      bOrList (memCount w.1.1.1.1 + 2 * w.1.1.1.1.nRegs) w.2.1 w.2.2)
    (fun w => let nIn := memCount w.1.1.1.1.1 + 2 * w.1.1.1.1.1.nRegs
      let rReadyPc := bMux nIn w.2.1 w.1.1.1.1.2.2.1 w.2.2 (idxPc w.1.1.1.1.1 w.1.1.2.2)
      let initBit := if w.1.1.2.2 == w.1.1.1.1.1.entry then w.1.1.1.1.2.2.2.1 else w.1.1.1.1.2.2.2.2
      bMux nIn rReadyPc.1 idxReady rReadyPc.2 initBit)
    (bOrList_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair Primrec.snd)) ?_
  refine primrec_let (fun w : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ)) × (List BOp × ℕ) =>
      bMux (memCount w.1.1.1.1.1 + 2 * w.1.1.1.1.1.nRegs) w.2.1 w.1.1.1.1.2.2.1 w.2.2 (idxPc w.1.1.1.1.1 w.1.1.2.2))
    (fun w => let initBit := if w.1.1.1.2.2 == w.1.1.1.1.1.1.entry then w.1.1.1.1.1.2.2.2.1 else w.1.1.1.1.1.2.2.2.2
      bMux (memCount w.1.1.1.1.1.1 + 2 * w.1.1.1.1.1.1.nRegs) w.2.1 idxReady w.2.2 initBit)
    (by
      have hP : Primrec (fun w : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ)) × (List BOp × ℕ) =>
          w.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      have hK : Primrec (fun w : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ)) × (List BOp × ℕ) =>
          w.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      have hIdxK : Primrec (fun w : ((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ)) × (List BOp × ℕ) =>
          idxPc w.1.1.1.1.1 w.1.1.2.2) :=
        Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
          (Primrec.nat_mul.comp (Primrec.const 3) (finProg_nRegs_primrec.comp hP))) hK
      exact bMux_primrec.comp ((nIn_finProg_primrec.comp hP).pair ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))).pair
          ((Primrec.snd.comp Primrec.snd).pair hIdxK))))) ?_
  have hBase : Primrec (fun w : (((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      w.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hK : Primrec (fun w : (((((FinProg × List BOp × ℕ × ℕ × ℕ) × (List BOp × ℕ)) × List BOp × ℕ) × (List BOp × List ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      w.1.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hInit := ifBool_primrec
    (Primrec.beq.comp hK (finProg_entry_primrec.comp (Primrec.fst.comp hBase)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hBase))))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hBase))))
  exact bMux_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp hBase)).pair
    ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.const idxReady).pair ((Primrec.snd.comp Primrec.snd).pair hInit))))

private theorem slpRel_primrec :
    Primrec (fun t : FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ) =>
      slpRel t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold slpRel
  refine buildMap_primrec (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.const 2) (finProg_nRegs_primrec.comp Primrec.fst)) ?_
  have hA : Primrec (fun x : (FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ =>
      let nIn := memCount x.1.1 + 2 * x.1.1.nRegs
      let ns := x.1.2.2.1[x.2.2 / 2]?.getD 0
      if x.2.2 % 2 == 1 then (x.2.1, ns) else bNot nIn x.2.1 ns) := by
    have hnIn : Primrec (fun x : (FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ =>
        memCount x.1.1 + 2 * x.1.1.nRegs) := nIn_finProg_primrec.comp (Primrec.fst.comp Primrec.fst)
    have hns : Primrec (fun x : (FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ =>
        x.1.2.2.1[x.2.2 / 2]?.getD 0) :=
      getElemD_primrec (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)) (Primrec.const 0)
    have hside : Primrec (fun x : (FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ =>
        x.2.2 % 2 == 1) :=
      Primrec.beq.comp
        (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)) (Primrec.const 1)
    exact ifBool_primrec hside ((Primrec.fst.comp Primrec.snd).pair hns)
      (bNot_primrec.comp (hnIn.pair ((Primrec.fst.comp Primrec.snd).pair hns)))
  refine primrec_let _ (fun a : ((FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ) × (List BOp × ℕ) =>
      let nIn := memCount a.1.1.1 + 2 * a.1.1.1.nRegs
      let rRecv := bNot nIn a.2.1 a.2.2
      let q := a.1.1.2.2.2[a.1.2.2 / 2]?.getD (0, 0, 0)
      let rP0 := bAnd nIn rRecv.1 a.2.2 q.2.2
      let rP1 := bAnd nIn rP0.1 a.2.2 q.1
      (rP1.1, ((rP0.2, rP1.2, rRecv.2), a.2.2))) hA ?_
  refine primrec_let (fun a : ((FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ) × (List BOp × ℕ) =>
      bNot (memCount a.1.1.1 + 2 * a.1.1.1.nRegs) a.2.1 a.2.2)
    (fun a => let nIn := memCount a.1.1.1.1 + 2 * a.1.1.1.1.nRegs
      let q := a.1.1.1.2.2.2[a.1.1.2.2 / 2]?.getD (0, 0, 0)
      let rP0 := bAnd nIn a.2.1 a.1.2.2 q.2.2
      let rP1 := bAnd nIn rP0.1 a.1.2.2 q.1
      (rP1.1, ((rP0.2, rP1.2, a.2.2), a.1.2.2)))
    (bNot_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)) ?_
  refine primrec_let (fun a : (((FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      let q := a.1.1.1.2.2.2[a.1.1.2.2 / 2]?.getD (0, 0, 0)
      bAnd (memCount a.1.1.1.1 + 2 * a.1.1.1.1.nRegs) a.2.1 a.1.2.2 q.2.2)
    (fun a => let q := a.1.1.1.1.2.2.2[a.1.1.1.2.2 / 2]?.getD (0, 0, 0)
      let rP1 := bAnd (memCount a.1.1.1.1.1 + 2 * a.1.1.1.1.1.nRegs) a.2.1 a.1.1.2.2 q.1
      (rP1.1, ((a.2.2, rP1.2, a.1.2.2), a.1.1.2.2)))
    (by
      have hq : Primrec (fun a : (((FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ) =>
          a.1.1.1.2.2.2[a.1.1.2.2 / 2]?.getD (0, 0, 0)) :=
        getElemD_primrec
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
          (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const 2))
          (Primrec.const (0, 0, 0))
      exact bAnd_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
        ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp (Primrec.snd.comp hq)))))) ?_
  refine primrec_let (fun a : ((((FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      let q := a.1.1.1.1.2.2.2[a.1.1.1.2.2 / 2]?.getD (0, 0, 0)
      bAnd (memCount a.1.1.1.1.1 + 2 * a.1.1.1.1.1.nRegs) a.2.1 a.1.1.2.2 q.1)
    (fun a => (a.2.1, ((a.1.2.2, a.2.2, a.1.1.2.2), a.1.1.1.2.2)))
    (by
      have hq : Primrec (fun a : ((((FinProg × List BOp × List ℕ × List (ℕ × ℕ × ℕ)) × List BOp × ℕ) × (List BOp × ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
          a.1.1.1.1.2.2.2[a.1.1.1.2.2 / 2]?.getD (0, 0, 0)) :=
        getElemD_primrec
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))
          (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.const 2))
          (Primrec.const (0, 0, 0))
      exact bAnd_primrec.comp ((nIn_finProg_primrec.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).pair
        ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair (Primrec.fst.comp hq))))) ?_
  exact (Primrec.fst.comp Primrec.snd).pair
    (((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))

private theorem controllerSLP_stage1_primrec :
    Primrec (fun P : FinProg =>
      let rSw := slpSw P
      let rNS := slpNS P rSw.1 rSw.2
      let rAddr := slpAddr P rNS.1
      let rInc := slpInc P rAddr.1
      let rDec := slpDec P rInc.1
      let rAddrSw := slpAddrSw P rDec.1 rAddr.2 rSw.2
      (rAddrSw.1, rSw.2, rNS.2, rAddr.2, rInc.2, rDec.2, rAddrSw.2)) := by
  refine primrec_let slpSw
    (fun a => let rNS := slpNS a.1 a.2.1 a.2.2; let rAddr := slpAddr a.1 rNS.1
      let rInc := slpInc a.1 rAddr.1; let rDec := slpDec a.1 rInc.1
      let rAS := slpAddrSw a.1 rDec.1 rAddr.2 a.2.2
      (rAS.1, a.2.2, rNS.2, rAddr.2, rInc.2, rDec.2, rAS.2)) slpSw_primrec ?_
  refine primrec_let (fun a : FinProg × (List BOp × List ℕ) => slpNS a.1 a.2.1 a.2.2)
    (fun a => let rAddr := slpAddr a.1.1 a.2.1; let rInc := slpInc a.1.1 rAddr.1
      let rDec := slpDec a.1.1 rInc.1; let rAS := slpAddrSw a.1.1 rDec.1 rAddr.2 a.1.2.2
      (rAS.1, a.1.2.2, a.2.2, rAddr.2, rInc.2, rDec.2, rAS.2)) slpNS_primrec ?_
  refine primrec_let (fun a : (FinProg × (List BOp × List ℕ)) × (List BOp × List ℕ) =>
      slpAddr a.1.1 a.2.1)
    (fun a => let rInc := slpInc a.1.1.1 a.2.1; let rDec := slpDec a.1.1.1 rInc.1
      let rAS := slpAddrSw a.1.1.1 rDec.1 a.2.2 a.1.1.2.2
      (rAS.1, a.1.1.2.2, a.1.2.2, a.2.2, rInc.2, rDec.2, rAS.2))
    (slpAddr_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)) ?_
  refine primrec_let (fun a : ((FinProg × (List BOp × List ℕ)) × (List BOp × List ℕ)) × (List BOp × List ℕ) =>
      slpInc a.1.1.1 a.2.1)
    (fun a => let rDec := slpDec a.1.1.1.1 a.2.1; let rAS := slpAddrSw a.1.1.1.1 rDec.1 a.1.2.2 a.1.1.1.2.2
      (rAS.1, a.1.1.1.2.2, a.1.1.2.2, a.1.2.2, a.2.2, rDec.2, rAS.2))
    (slpInc_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)) ?_
  refine primrec_let (fun a : (((FinProg × (List BOp × List ℕ)) × (List BOp × List ℕ)) × (List BOp × List ℕ)) × (List BOp × ℕ) =>
      slpDec a.1.1.1.1 a.2.1)
    (fun a => let rAS := slpAddrSw a.1.1.1.1.1 a.2.1 a.1.1.2.2 a.1.1.1.1.2.2
      (rAS.1, a.1.1.1.1.2.2, a.1.1.1.2.2, a.1.1.2.2, a.1.2.2, a.2.2, rAS.2))
    (slpDec_primrec.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.fst.comp Primrec.snd)) ?_
  refine primrec_let (fun a : ((((FinProg × (List BOp × List ℕ)) × (List BOp × List ℕ)) × (List BOp × List ℕ)) × (List BOp × ℕ)) × (List BOp × ℕ) =>
      slpAddrSw a.1.1.1.1.1 a.2.1 a.1.1.2.2 a.1.1.1.1.2.2)
    (fun a => (a.2.1, a.1.1.1.1.1.2.2, a.1.1.1.1.2.2, a.1.1.1.2.2, a.1.1.2.2, a.1.2.2, a.2.2))
    (slpAddrSw_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))))) ?_
  exact (Primrec.fst.comp Primrec.snd).pair
    ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))).pair
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
            ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))))))

private theorem controllerSLP_stage2_primrec :
    Primrec (fun t : FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
      let P := t.1; let ops := t.2.1; let swW := t.2.2.1; let nsW := t.2.2.2.1
      let addrW := t.2.2.2.2.1; let incW := t.2.2.2.2.2.1; let decW := t.2.2.2.2.2.2.1
      let addrSwW := t.2.2.2.2.2.2.2
      let ph := slpPhases P ops addrSwW
      let rQ := slpQ P ph.ops ph.s2W incW decW addrW swW
      let rPc := slpPc P rQ.1 ph.s3W ph.oneW ph.zeroW
      let rRel := slpRel P rPc.1 nsW rQ.2
      let memOut : List ℕ :=
        [ph.oneW, ph.newPh1W, ph.newPh2W, ph.newJustW, ph.newTZW] ++
        nsW ++ rQ.2.map (fun q => q.1) ++ rQ.2.map (fun q => q.2.1) ++ rPc.2
      (⟨memCount P, P.nRegs, rRel.1, memOut, rRel.2.map Prod.fst, rRel.2.map Prod.snd⟩ : SLP)) := by
  refine primrec_let (fun t : FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ =>
      phaseWiresEquiv (slpPhases t.1 t.2.1 t.2.2.2.2.2.2.2))
    (fun a => let ph := a.2
      let rQ := slpQ a.1.1 ph.1 ph.2.1 a.1.2.2.2.2.2.1 a.1.2.2.2.2.2.2.1 a.1.2.2.2.2.1 a.1.2.2.1
      let rPc := slpPc a.1.1 rQ.1 ph.2.2.1 ph.2.2.2.2.2.2.2.1 ph.2.2.2.2.2.2.2.2
      let rRel := slpRel a.1.1 rPc.1 a.1.2.2.2.1 rQ.2
      let memOut := [ph.2.2.2.2.2.2.2.1, ph.2.2.2.1, ph.2.2.2.2.1, ph.2.2.2.2.2.1, ph.2.2.2.2.2.2.1] ++
        a.1.2.2.2.1 ++ rQ.2.map (fun q => q.1) ++ rQ.2.map (fun q => q.2.1) ++ rPc.2
      (⟨memCount a.1.1, a.1.1.nRegs, rRel.1, memOut, rRel.2.map Prod.fst, rRel.2.map Prod.snd⟩ : SLP))
    (phaseWiresTo_primrec.comp (slpPhases_primrec.comp (Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))))) ?_
  refine primrec_let (fun a : (FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      slpQ a.1.1 a.2.1 a.2.2.1 a.1.2.2.2.2.2.1 a.1.2.2.2.2.2.2.1 a.1.2.2.2.2.1 a.1.2.2.1)
    (fun a => let ph := a.1.2
      let rPc := slpPc a.1.1.1 a.2.1 ph.2.2.1 ph.2.2.2.2.2.2.2.1 ph.2.2.2.2.2.2.2.2
      let rRel := slpRel a.1.1.1 rPc.1 a.1.1.2.2.2.1 a.2.2
      let memOut := [ph.2.2.2.2.2.2.2.1, ph.2.2.2.1, ph.2.2.2.2.1, ph.2.2.2.2.2.1, ph.2.2.2.2.2.2.1] ++
        a.1.1.2.2.2.1 ++ a.2.2.map (fun q => q.1) ++ a.2.2.map (fun q => q.2.1) ++ rPc.2
      (⟨memCount a.1.1.1, a.1.1.1.nRegs, rRel.1, memOut, rRel.2.map Prod.fst, rRel.2.map Prod.snd⟩ : SLP))
    (slpQ_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).pair
            ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))).pair
              ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
                (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))))) ?_
  refine primrec_let (fun a : ((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ)) =>
      slpPc a.1.1.1 a.2.1 a.1.2.2.2.1 a.1.2.2.2.2.2.2.2.2.1 a.1.2.2.2.2.2.2.2.2.2)
    (fun a => let ph := a.1.1.2
      let rRel := slpRel a.1.1.1.1 a.2.1 a.1.1.1.2.2.2.1 a.1.2.2
      let memOut := [ph.2.2.2.2.2.2.2.1, ph.2.2.2.1, ph.2.2.2.2.1, ph.2.2.2.2.2.1, ph.2.2.2.2.2.2.1] ++
        a.1.1.1.2.2.2.1 ++ a.1.2.2.map (fun q => q.1) ++ a.1.2.2.map (fun q => q.2.1) ++ a.2.2
      (⟨memCount a.1.1.1.1, a.1.1.1.1.nRegs, rRel.1, memOut, rRel.2.map Prod.fst, rRel.2.map Prod.snd⟩ : SLP))
    (slpPc_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))))).pair
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))))))))) ?_
  refine primrec_let (fun a : (((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ))) × (List BOp × List ℕ) =>
      slpRel a.1.1.1.1 a.2.1 a.1.1.1.2.2.2.1 a.1.2.2)
    (fun a => let ph := a.1.1.1.2
      let memOut := [ph.2.2.2.2.2.2.2.1, ph.2.2.2.1, ph.2.2.2.2.1, ph.2.2.2.2.2.1, ph.2.2.2.2.2.2.1] ++
        a.1.1.1.1.2.2.2.1 ++ a.1.1.2.2.map (fun q => q.1) ++ a.1.1.2.2.map (fun q => q.2.1) ++ a.1.2.2
      (⟨memCount a.1.1.1.1.1, a.1.1.1.1.1.nRegs, a.2.1, memOut, a.2.2.map Prod.fst, a.2.2.map Prod.snd⟩ : SLP))
    (slpRel_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))) ?_
  have hP : Primrec (fun a : ((((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ))) × (List BOp × List ℕ)) ×
        (List BOp × List ((ℕ × ℕ × ℕ) × ℕ)) => a.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hPh : Primrec (fun a : ((((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ))) × (List BOp × List ℕ)) ×
        (List BOp × List ((ℕ × ℕ × ℕ) × ℕ)) => a.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hNS : Primrec (fun a : ((((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ))) × (List BOp × List ℕ)) ×
        (List BOp × List ((ℕ × ℕ × ℕ) × ℕ)) => a.1.1.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))
  have hQ2 : Primrec (fun a : ((((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ))) × (List BOp × List ℕ)) ×
        (List BOp × List ((ℕ × ℕ × ℕ) × ℕ)) => a.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hPc2 : Primrec (fun a : ((((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ))) × (List BOp × List ℕ)) ×
        (List BOp × List ((ℕ × ℕ × ℕ) × ℕ)) => a.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hMemHdr :=
    Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hPh))))))))
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hPh))))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hPh)))))
          (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hPh))))))
            (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hPh)))))))
              (Primrec.const [])))))
  have hQ1s := Primrec.list_map hQ2 (Primrec.fst.comp₂ Primrec₂.right)
  have hQ3s := Primrec.list_map hQ2 (Primrec.fst.comp₂ (Primrec.snd.comp₂ Primrec₂.right))
  have hMemOut := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp hMemHdr hNS) hQ1s) hQ3s) hPc2
  have hRel2 : Primrec (fun a : ((((FinProg × List BOp × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) ×
        (List BOp × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × (List BOp × List (ℕ × ℕ × ℕ))) × (List BOp × List ℕ)) ×
        (List BOp × List ((ℕ × ℕ × ℕ) × ℕ)) => a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hRelP := Primrec.list_map hRel2 (Primrec.fst.comp₂ Primrec₂.right)
  have hRelQ := Primrec.list_map hRel2 (Primrec.snd.comp₂ Primrec₂.right)
  exact slpOf_primrec.comp
    ((memCount_primrec.comp hP).pair ((finProg_nRegs_primrec.comp hP).pair
      ((Primrec.fst.comp Primrec.snd).pair (hMemOut.pair (hRelP.pair hRelQ)))))

private theorem controllerSLP_primrec : Primrec controllerSLP :=
  (controllerSLP_stage2_primrec.comp (Primrec.id.pair controllerSLP_stage1_primrec)).of_eq fun _ => rfl

/-! ### 5. `lowerSLP` is primitive recursive -/

private theorem originMem_primrec : Primrec Origin.mem :=
  originOf_primrec.comp Primrec.sumInl

private theorem originReport_primrec : Primrec₂ Origin.report :=
  (originOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))).to₂

private theorem originGateProbe_primrec : Primrec Origin.gateProbe :=
  originOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))

private theorem originGateCont_primrec : Primrec Origin.gateCont :=
  originOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id)))

private theorem gateUnary_primrec : Primrec GateSpec.unary :=
  gateSpecOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))

private theorem gateNor_primrec : Primrec₂ GateSpec.nor :=
  (gateSpecOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id))).to₂

private theorem tapWire_primrec :
    Primrec (fun t : List GateSpec × List Origin × ℕ => tapWire t.1 t.2.1 t.2.2) := by
  unfold tapWire
  have ho : Primrec (fun t : List GateSpec × List Origin × ℕ => t.2.1[t.2.2]?.getD (.mem 0)) :=
    getElemD_primrec (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (Primrec.const (Origin.mem 0))
  have hg1 : Primrec (fun t : List GateSpec × List Origin × ℕ => t.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have hg2 : Primrec (fun t : List GateSpec × List Origin × ℕ => t.1.length + 1) :=
    Primrec.succ.comp hg1
  have hgs := Primrec.list_append.comp Primrec.fst
    (Primrec.list_cons.comp (gateUnary_primrec.comp ho)
      (Primrec.list_cons.comp (gateUnary_primrec.comp (originGateProbe_primrec.comp hg1))
        (Primrec.const [])))
  have hcur := Primrec.list_set.comp (Primrec.fst.comp Primrec.snd)
    ((Primrec.snd.comp Primrec.snd).pair (originGateCont_primrec.comp hg1))
  exact hgs.pair (hcur.pair hg2)

private theorem lowerStep_primrec :
    Primrec (fun t : (List GateSpec × List Origin) × BOp => lowerStep t.1.1 t.1.2 t.2) := by
  have he : Primrec (fun t : (List GateSpec × List Origin) × BOp => bOpEquiv t.2) :=
    bOpTo_primrec.comp Primrec.snd
  have hC : Primrec (fun t : (List GateSpec × List Origin) × BOp =>
      (t.1.1 ++ [.const1], t.1.2 ++ [.gateProbe t.1.1.length])) :=
    (Primrec.list_concat.comp (Primrec.fst.comp Primrec.fst) (Primrec.const GateSpec.const1)).pair
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst)
        (originGateProbe_primrec.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))))
  have hNot : Primrec₂ (fun (t : (List GateSpec × List Origin) × BOp) (w : ℕ) =>
      let r := tapWire t.1.1 t.1.2 w
      (r.1 ++ [.unary (.gateProbe r.2.2)], r.2.1 ++ [.gateProbe r.1.length])) := by
    refine (primrec_let (fun z : ((List GateSpec × List Origin) × BOp) × ℕ => tapWire z.1.1.1 z.1.1.2 z.2)
      (fun a => (a.2.1 ++ [.unary (.gateProbe a.2.2.2)], a.2.2.1 ++ [.gateProbe a.2.1.length]))
      (tapWire_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))) ?_).to₂
    exact (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd)
      (gateUnary_primrec.comp (originGateProbe_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
      (Primrec.list_concat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (originGateProbe_primrec.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
  have hNor : Primrec₂ (fun (t : (List GateSpec × List Origin) × BOp) (ws : ℕ × ℕ) =>
      let r1 := tapWire t.1.1 t.1.2 ws.1
      let r2 := tapWire r1.1 r1.2.1 ws.2
      (r2.1 ++ [.nor (.gateProbe r1.2.2) (.gateProbe r2.2.2)], r2.2.1 ++ [.gateProbe r2.1.length])) := by
    refine (primrec_let (fun z : ((List GateSpec × List Origin) × BOp) × (ℕ × ℕ) => tapWire z.1.1.1 z.1.1.2 z.2.1)
      (fun a => let r2 := tapWire a.2.1 a.2.2.1 a.1.2.2
        (r2.1 ++ [.nor (.gateProbe a.2.2.2) (.gateProbe r2.2.2)], r2.2.1 ++ [.gateProbe r2.1.length]))
      (tapWire_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)))) ?_).to₂
    refine primrec_let (fun a : (((List GateSpec × List Origin) × BOp) × (ℕ × ℕ)) × (List GateSpec × List Origin × ℕ) =>
        tapWire a.2.1 a.2.2.1 a.1.2.2)
      (fun a => (a.2.1 ++ [.nor (.gateProbe a.1.2.2.2) (.gateProbe a.2.2.2)], a.2.2.1 ++ [.gateProbe a.2.1.length]))
      (tapWire_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) ?_
    exact (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd)
      (gateNor_primrec.comp
        (originGateProbe_primrec.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (originGateProbe_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
      (Primrec.list_concat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (originGateProbe_primrec.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
  have h := Primrec.sumCasesOn he (hC.comp Primrec.fst).to₂
    (Primrec.sumCasesOn Primrec.snd
      (hNot.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hNor.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact h.of_eq fun t => by cases t.2 <;> rfl

attribute [local irreducible] tapWire lowerStep

private theorem lowerSLP_primrec : Primrec lowerSLP := by
  unfold lowerSLP
  have hNMem : Primrec SLP.nMem := Primrec.fst.comp slpTo_primrec
  have hNRegs : Primrec SLP.nRegs := Primrec.fst.comp (Primrec.snd.comp slpTo_primrec)
  have hOps : Primrec SLP.ops := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp slpTo_primrec))
  have hMemOut : Primrec SLP.memOut := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp slpTo_primrec)))
  have hRelPOut : Primrec SLP.relPOut := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp slpTo_primrec))))
  have hRelQOut : Primrec SLP.relQOut := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp slpTo_primrec))))
  have hNIn : Primrec SLP.nIn := Primrec.nat_add.comp hNMem (Primrec.nat_mul.comp (Primrec.const 2) hNRegs)
  have hInit : Primrec (fun S : SLP =>
      let gMem := (List.range S.nMem).map fun i => GateSpec.unary (.mem i)
      let gRep := (List.range (2 * S.nRegs)).map fun k => GateSpec.unary (.report (k / 2) (k % 2 == 1))
      let gMemPos := (List.range S.nMem).map fun i => GateSpec.unary (.gateProbe i)
      let gs0 := gMem ++ gRep ++ gMemPos
      let cur0 := (List.range S.nMem).map (fun i => Origin.gateProbe (S.nIn + i)) ++
        (List.range (2 * S.nRegs)).map (fun k => Origin.gateProbe (S.nMem + k))
      S.ops.foldl (fun p op => lowerStep p.1 p.2 op) (gs0, cur0)) := by
    have hgMem := Primrec.list_map (Primrec.list_range.comp hNMem)
      (gateUnary_primrec.comp (originMem_primrec.comp Primrec.snd)).to₂
    have hgRep := Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) hNRegs))
      (gateUnary_primrec.comp (originReport_primrec.comp
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))
        (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1)))).to₂
    have hgMemPos := Primrec.list_map (Primrec.list_range.comp hNMem)
      (gateUnary_primrec.comp (originGateProbe_primrec.comp Primrec.snd)).to₂
    have hgs0 := Primrec.list_append.comp (Primrec.list_append.comp hgMem hgRep) hgMemPos
    have hcur0 := Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp hNMem)
        (originGateProbe_primrec.comp (Primrec.nat_add.comp (hNIn.comp Primrec.fst) Primrec.snd)).to₂)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) hNRegs))
        (originGateProbe_primrec.comp (Primrec.nat_add.comp (hNMem.comp Primrec.fst) Primrec.snd)).to₂)
    exact Primrec.list_foldl hOps (hgs0.pair hcur0) (lowerStep_primrec.comp Primrec.snd).to₂
  have hTap1 : Primrec (fun z : (List GateSpec × List Origin × List ℕ) × ℕ =>
      let r := tapWire z.1.1 z.1.2.1 z.2
      (r.1, r.2.1, z.1.2.2 ++ [r.2.2])) :=
    primrec_let (fun z : (List GateSpec × List Origin × List ℕ) × ℕ => tapWire z.1.1 z.1.2.1 z.2)
      (fun a => (a.2.1, a.2.2.1, a.1.1.2.2 ++ [a.2.2.2]))
      (tapWire_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.list_concat.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hTap3 : Primrec (fun z : (List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
      let r1 := tapWire z.1.1 z.1.2.1 z.2.1
      let r2 := tapWire r1.1 r1.2.1 z.2.2.1
      let r3 := tapWire r2.1 r2.2.1 z.2.2.2
      (r3.1, r3.2.1, z.1.2.2 ++ [(r1.2.2, r2.2.2, r3.2.2)])) := by
    refine primrec_let (fun z : (List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        tapWire z.1.1 z.1.2.1 z.2.1)
      (fun a => let r2 := tapWire a.2.1 a.2.2.1 a.1.2.2.1
        let r3 := tapWire r2.1 r2.2.1 a.1.2.2.2
        (r3.1, r3.2.1, a.1.1.2.2 ++ [(a.2.2.2, r2.2.2, r3.2.2)]))
      (tapWire_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)))) ?_
    refine primrec_let (fun a : ((List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (List GateSpec × List Origin × ℕ) =>
        tapWire a.2.1 a.2.2.1 a.1.2.2.1)
      (fun a => let r3 := tapWire a.2.1 a.2.2.1 a.1.1.2.2.2
        (r3.1, r3.2.1, a.1.1.1.2.2 ++ [(a.1.2.2.2, a.2.2.2, r3.2.2)]))
      (tapWire_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))) ?_
    refine primrec_let (fun a : (((List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (List GateSpec × List Origin × ℕ)) × (List GateSpec × List Origin × ℕ) =>
        tapWire a.2.1 a.2.2.1 a.1.1.2.2.2)
      (fun a => (a.2.1, a.2.2.1, a.1.1.1.1.2.2 ++ [(a.1.1.2.2.2, a.1.2.2.2, a.2.2.2)]))
      (tapWire_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))) ?_
    exact (Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.list_concat.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  refine primrec_let _ (fun a : SLP × (List GateSpec × List Origin) =>
      let r2 := a.1.memOut.foldl (fun acc w => let r := tapWire acc.1 acc.2.1 w; (r.1, r.2.1, acc.2.2 ++ [r.2.2]))
        (a.2.1, a.2.2, []);
      let r3 := a.1.relPOut.foldl (fun acc t =>
        let r1 := tapWire acc.1 acc.2.1 t.1; let r2 := tapWire r1.1 r1.2.1 t.2.1;
        let r3 := tapWire r2.1 r2.2.1 t.2.2; (r3.1, r3.2.1, acc.2.2 ++ [(r1.2.2, r2.2.2, r3.2.2)]))
        (r2.1, r2.2.1, []);
      let r4 := a.1.relQOut.foldl (fun acc w => let r := tapWire acc.1 acc.2.1 w; (r.1, r.2.1, acc.2.2 ++ [r.2.2]))
        (r3.1, r3.2.1, []);
      (⟨a.1.nMem, a.1.nRegs, r4.1, r2.2.2, r3.2.2, r4.2.2⟩ : GateCircuit)) hInit ?_
  refine primrec_let (fun a : SLP × (List GateSpec × List Origin) =>
      a.1.memOut.foldl (fun acc w => let r := tapWire acc.1 acc.2.1 w; (r.1, r.2.1, acc.2.2 ++ [r.2.2]))
        (a.2.1, a.2.2, []))
    (fun a =>
      let r3 := a.1.1.relPOut.foldl (fun acc t =>
        let r1 := tapWire acc.1 acc.2.1 t.1; let r2 := tapWire r1.1 r1.2.1 t.2.1;
        let r3 := tapWire r2.1 r2.2.1 t.2.2; (r3.1, r3.2.1, acc.2.2 ++ [(r1.2.2, r2.2.2, r3.2.2)]))
        (a.2.1, a.2.2.1, []);
      let r4 := a.1.1.relQOut.foldl (fun acc w => let r := tapWire acc.1 acc.2.1 w; (r.1, r.2.1, acc.2.2 ++ [r.2.2]))
        (r3.1, r3.2.1, []);
      (⟨a.1.1.nMem, a.1.1.nRegs, r4.1, a.2.2.2, r3.2.2, r4.2.2⟩ : GateCircuit))
    (Primrec.list_foldl (hMemOut.comp Primrec.fst)
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.const [])))
      (hTap1.comp Primrec.snd).to₂) ?_
  refine primrec_let (fun a : (SLP × (List GateSpec × List Origin)) × (List GateSpec × List Origin × List ℕ) =>
      a.1.1.relPOut.foldl (fun acc t =>
        let r1 := tapWire acc.1 acc.2.1 t.1; let r2 := tapWire r1.1 r1.2.1 t.2.1;
        let r3 := tapWire r2.1 r2.2.1 t.2.2; (r3.1, r3.2.1, acc.2.2 ++ [(r1.2.2, r2.2.2, r3.2.2)]))
        (a.2.1, a.2.2.1, []))
    (fun a =>
      let r4 := a.1.1.1.relQOut.foldl (fun acc w => let r := tapWire acc.1 acc.2.1 w; (r.1, r.2.1, acc.2.2 ++ [r.2.2]))
        (a.2.1, a.2.2.1, []);
      (⟨a.1.1.1.nMem, a.1.1.1.nRegs, r4.1, a.1.2.2.2, a.2.2.2, r4.2.2⟩ : GateCircuit))
    (Primrec.list_foldl (hRelPOut.comp (Primrec.fst.comp Primrec.fst))
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.const [])))
      (hTap3.comp Primrec.snd).to₂) ?_
  refine primrec_let (fun a : ((SLP × (List GateSpec × List Origin)) × (List GateSpec × List Origin × List ℕ)) ×
        (List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) =>
      a.1.1.1.relQOut.foldl (fun acc w => let r := tapWire acc.1 acc.2.1 w; (r.1, r.2.1, acc.2.2 ++ [r.2.2]))
        (a.2.1, a.2.2.1, []))
    (fun a => (⟨a.1.1.1.1.nMem, a.1.1.1.1.nRegs, a.2.1, a.1.1.2.2.2, a.1.2.2.2, a.2.2.2⟩ : GateCircuit))
    (Primrec.list_foldl (hRelQOut.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.const [])))
      (hTap1.comp Primrec.snd).to₂) ?_
  have hS : Primrec (fun a : (((SLP × (List GateSpec × List Origin)) × (List GateSpec × List Origin × List ℕ)) ×
        (List GateSpec × List Origin × List (ℕ × ℕ × ℕ))) × (List GateSpec × List Origin × List ℕ) =>
      a.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact gateCircuitOf_primrec.comp
    ((hNMem.comp hS).pair ((hNRegs.comp hS).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))

/-! ### 6. `compileNetwork` is primitive recursive -/

private theorem gcNMem_primrec : Primrec GateCircuit.nMem := Primrec.fst.comp gateCircuitTo_primrec
private theorem gcNRegs_primrec : Primrec GateCircuit.nRegs := Primrec.fst.comp (Primrec.snd.comp gateCircuitTo_primrec)
private theorem gcGates_primrec : Primrec GateCircuit.gates := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp gateCircuitTo_primrec))
private theorem gcMemOut_primrec : Primrec GateCircuit.memOut := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp gateCircuitTo_primrec)))
private theorem gcRelPOut_primrec : Primrec GateCircuit.relPOut := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp gateCircuitTo_primrec))))
private theorem gcRelQOut_primrec : Primrec GateCircuit.relQOut := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp gateCircuitTo_primrec))))

private theorem netE_primrec : Primrec netE :=
  Primrec.nat_mul.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.list_length.comp gcGates_primrec) (Primrec.const 10))

private theorem gateBase_primrec : Primrec₂ gateBase :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (netE_primrec.comp Primrec.fst))
    (Primrec.nat_mul.comp (Primrec.const 100) Primrec.snd)).to₂

private theorem otherSide_primrec : Primrec otherSide :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
    Primrec.succ Primrec.pred

private theorem originDelayDur_primrec :
    Primrec (fun t : GateCircuit × ℕ × Origin => originDelayDur t.1 t.2.1 t.2.2) := by
  have hC : Primrec (fun t : GateCircuit × ℕ × Origin => t.1) := Primrec.fst
  have hg : Primrec (fun t : GateCircuit × ℕ × Origin => t.2.1) := Primrec.fst.comp Primrec.snd
  have hgb := gateBase_primrec.comp hC hg
  have he := netE_primrec.comp hC
  have h := originCases_primrec (f := fun t : GateCircuit × ℕ × Origin => t.2.2)
    (Primrec.snd.comp Primrec.snd)
    (by
      have hgm := getElemD_primrec (gcMemOut_primrec.comp (hC.comp Primrec.fst)) Primrec.snd (Primrec.const 0)
      exact (Primrec.nat_sub.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 900) (he.comp Primrec.fst)) (hgb.comp Primrec.fst))
        (Primrec.nat_add.comp (gateBase_primrec.comp (hC.comp Primrec.fst) hgm) (Primrec.const 6))).to₂)
    (Primrec.nat_sub.comp (hgb.comp Primrec.fst)
      (Primrec.nat_add.comp (he.comp Primrec.fst) (Primrec.const 11))).to₂
    (Primrec.nat_sub.comp (hgb.comp Primrec.fst)
      (Primrec.nat_add.comp (gateBase_primrec.comp (hC.comp Primrec.fst) Primrec.snd) (Primrec.const 6))).to₂
    (Primrec.nat_sub.comp (hgb.comp Primrec.fst)
      (Primrec.nat_add.comp (gateBase_primrec.comp (hC.comp Primrec.fst) Primrec.snd) (Primrec.const 15))).to₂
  exact h.of_eq fun t => by cases t.2.2 <;> rfl

private theorem delGate0Dur_primrec : Primrec₂ delGate0Dur := by
  have h := Primrec.option_casesOn
    (Primrec.list_getElem?.comp (gcGates_primrec.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1)
    (gateSpecCases_primrec (f := fun z : (GateCircuit × ℕ) × GateSpec => z.2) Primrec.snd
      (Primrec.const 1)
      (originDelayDur_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))).to₂
      (originDelayDur_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)))).to₂).to₂
  exact h.to₂.of_eq fun C g => by
    unfold delGate0Dur
    cases C.gates[g]? with
    | none => rfl
    | some s => cases s <;> rfl

private theorem delGate1Dur_primrec : Primrec₂ delGate1Dur := by
  have h := Primrec.option_casesOn
    (Primrec.list_getElem?.comp (gcGates_primrec.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1)
    (gateSpecCases_primrec (f := fun z : (GateCircuit × ℕ) × GateSpec => z.2) Primrec.snd
      (Primrec.const 1)
      (Primrec.const 1).to₂
      (originDelayDur_primrec.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd)))).to₂).to₂
  exact h.to₂.of_eq fun C g => by
    unfold delGate1Dur
    cases C.gates[g]? with
    | none => rfl
    | some s => cases s <;> rfl

private theorem relPGateOf_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => relPGateOf t.1 t.2.1 t.2.2) := by
  unfold relPGateOf
  have ht : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.relPOut[t.2.1]?.getD (0, 0, 0)) :=
    getElemD_primrec (gcRelPOut_primrec.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.const (0, 0, 0))
  exact primrec_let _ (fun w : (GateCircuit × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      if w.1.2.2 = 0 then w.2.1 else if w.1.2.2 = 1 then w.2.2.1 else w.2.2.2) ht
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private theorem delRelPDur_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => delRelPDur t.1 t.2.1 t.2.2) := by
  unfold delRelPDur
  exact Primrec.nat_sub.comp
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 600) (netE_primrec.comp Primrec.fst))
      (Primrec.const 6))
    (Primrec.nat_add.comp (gateBase_primrec.comp Primrec.fst relPGateOf_primrec) (Primrec.const 6))

private theorem delRelQDur_primrec : Primrec₂ delRelQDur := by
  unfold delRelQDur
  have hq : Primrec (fun t : GateCircuit × ℕ => t.1.relQOut[t.2]?.getD 0) :=
    getElemD_primrec (gcRelQOut_primrec.comp Primrec.fst) Primrec.snd (Primrec.const 0)
  exact (Primrec.nat_sub.comp
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 50) (netE_primrec.comp Primrec.fst))
      (Primrec.const 6))
    (Primrec.nat_add.comp (gateBase_primrec.comp Primrec.fst hq) (Primrec.const 6))).to₂

private theorem stMain_primrec : Primrec₂ stMain := Primrec₂.right
private theorem stDet_primrec : Primrec₂ stDet :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (gcNRegs_primrec.comp Primrec.fst)) Primrec.snd).to₂
private theorem stRelP_primrec : Primrec (fun t : GateCircuit × ℕ × ℕ => stRelP t.1 t.2.1 t.2.2) := by
  unfold stRelP
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hR)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR)))
    (Primrec.snd.comp Primrec.snd)
private theorem stRelQ_primrec : Primrec (fun t : GateCircuit × ℕ × ℕ => stRelQ t.1 t.2.1 t.2.2) := by
  unfold stRelQ
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) hR)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR)))
    (Primrec.snd.comp Primrec.snd)
private theorem stGate_primrec : Primrec (fun t : GateCircuit × ℕ × ℕ => stGate t.1 t.2.1 t.2.2) := by
  unfold stGate
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) hR)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hG))
    (Primrec.snd.comp Primrec.snd)
private theorem stDelGate0_primrec : Primrec (fun t : GateCircuit × ℕ × ℕ => stDelGate0 t.1 t.2.1 t.2.2) := by
  unfold stDelGate0
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) hR) (Primrec.nat_mul.comp (Primrec.const 2) hG))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hG))
    (Primrec.snd.comp Primrec.snd)
private theorem stDelGate1_primrec : Primrec (fun t : GateCircuit × ℕ × ℕ => stDelGate1 t.1 t.2.1 t.2.2) := by
  unfold stDelGate1
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) hR) (Primrec.nat_mul.comp (Primrec.const 4) hG))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hG))
    (Primrec.snd.comp Primrec.snd)
private theorem stDelRelP_primrec : Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => stDelRelP t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold stDelRelP
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) hR) (Primrec.nat_mul.comp (Primrec.const 6) hG))
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 3)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
private theorem stDelRelQ_primrec : Primrec (fun t : GateCircuit × ℕ × ℕ => stDelRelQ t.1 t.2.1 t.2.2) := by
  unfold stDelRelQ
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 24) hR) (Primrec.nat_mul.comp (Primrec.const 6) hG))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR)))
    (Primrec.snd.comp Primrec.snd)

attribute [local irreducible] stMain stDet stRelP stRelQ stGate stDelGate0 stDelGate1
  stDelRelP stDelRelQ delGate0Dur delGate1Dur delRelPDur delRelQDur

private theorem classInfo_primrec : Primrec₂ classInfo := by
  have hK : Primrec (fun t : GateCircuit × ℕ => 2 * t.1.nRegs) :=
    Primrec.nat_mul.comp (Primrec.const 2) (gcNRegs_primrec.comp Primrec.fst)
  have hG : Primrec (fun t : GateCircuit × ℕ => t.1.gates.length) :=
    Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  have he : Primrec (fun t : GateCircuit × ℕ => netE t.1) := netE_primrec.comp Primrec.fst
  have hc : Primrec (fun t : GateCircuit × ℕ => t.2) := Primrec.snd
  have mulC (k : ℕ) {f : GateCircuit × ℕ → ℕ} (hf : Primrec f) : Primrec (fun t => k * f t) :=
    Primrec.nat_mul.comp (Primrec.const k) hf
  have ltP {f g : GateCircuit × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
      PrimrecPred (fun t => f t < g t) := Primrec.nat_lt.comp hf hg
  have eqC (k : ℕ) {f : GateCircuit × ℕ → ℕ} (hf : Primrec f) :
      PrimrecPred (fun t => f t = k) := Primrec.eq.comp hf (Primrec.const k)
  have hB0 : Primrec (fun t : GateCircuit × ℕ =>
      (stMain t.1 (t.2 / 4),
        if t.2 % 4 = 0 then 500 * netE t.1 else if t.2 % 4 = 1 then 200 * netE t.1
        else if t.2 % 4 = 2 then 100 * netE t.1 else netE t.1)) :=
    (stMain_primrec.comp Primrec.fst (Primrec.nat_div.comp hc (Primrec.const 4))).pair
      (Primrec.ite (eqC 0 (Primrec.nat_mod.comp hc (Primrec.const 4))) (mulC 500 he)
        (Primrec.ite (eqC 1 (Primrec.nat_mod.comp hc (Primrec.const 4))) (mulC 200 he)
          (Primrec.ite (eqC 2 (Primrec.nat_mod.comp hc (Primrec.const 4))) (mulC 100 he) he)))
  have hB1 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - 4 * (2 * t.1.nRegs)
      (stDet t.1 (off / 3), if off % 3 = 0 then 20 else 1)) := by
    have hoff := Primrec.nat_sub.comp hc (mulC 4 hK)
    exact (stDet_primrec.comp Primrec.fst (Primrec.nat_div.comp hoff (Primrec.const 3))).pair
      (Primrec.ite (eqC 0 (Primrec.nat_mod.comp hoff (Primrec.const 3))) (Primrec.const 20) (Primrec.const 1))
  have hB2 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - 7 * (2 * t.1.nRegs); let pk := off / 4; let slot := off % 4
      (stRelP t.1 (pk / (2 * t.1.nRegs)) (pk % (2 * t.1.nRegs)),
        if slot = 0 then 1 else if slot = 1 then 100 * netE t.1 + 5
        else if slot = 2 then 200 * netE t.1 + 5 else 350 * netE t.1 + 5)) := by
    have hoff := Primrec.nat_sub.comp hc (mulC 7 hK)
    have hpk := Primrec.nat_div.comp hoff (Primrec.const 4)
    have hslot := Primrec.nat_mod.comp hoff (Primrec.const 4)
    exact (stRelP_primrec.comp (Primrec.fst.pair ((Primrec.nat_div.comp hpk hK).pair (Primrec.nat_mod.comp hpk hK)))).pair
      (Primrec.ite (eqC 0 hslot) (Primrec.const 1)
        (Primrec.ite (eqC 1 hslot) (Primrec.nat_add.comp (mulC 100 he) (Primrec.const 5))
          (Primrec.ite (eqC 2 hslot) (Primrec.nat_add.comp (mulC 200 he) (Primrec.const 5))
            (Primrec.nat_add.comp (mulC 350 he) (Primrec.const 5)))))
  have hB3 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - 15 * (2 * t.1.nRegs); let pk := off / 2
      (stRelQ t.1 (pk / (2 * t.1.nRegs)) (pk % (2 * t.1.nRegs)),
        if off % 2 = 0 then 1 else 900 * netE t.1 + 5)) := by
    have hoff := Primrec.nat_sub.comp hc (mulC 15 hK)
    have hpk := Primrec.nat_div.comp hoff (Primrec.const 2)
    exact (stRelQ_primrec.comp (Primrec.fst.pair ((Primrec.nat_div.comp hpk hK).pair (Primrec.nat_mod.comp hpk hK)))).pair
      (Primrec.ite (eqC 0 (Primrec.nat_mod.comp hoff (Primrec.const 2))) (Primrec.const 1)
        (Primrec.nat_add.comp (mulC 900 he) (Primrec.const 5)))
  have hB4 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - 19 * (2 * t.1.nRegs); let pg := off / 3
      (stGate t.1 (pg / t.1.gates.length) (pg % t.1.gates.length),
        if off % 3 = 0 then 1 else 15)) := by
    have hoff := Primrec.nat_sub.comp hc (mulC 19 hK)
    have hpg := Primrec.nat_div.comp hoff (Primrec.const 3)
    exact (stGate_primrec.comp (Primrec.fst.pair ((Primrec.nat_div.comp hpg hG).pair (Primrec.nat_mod.comp hpg hG)))).pair
      (Primrec.ite (eqC 0 (Primrec.nat_mod.comp hoff (Primrec.const 3))) (Primrec.const 1) (Primrec.const 15))
  have hB5 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - (19 * (2 * t.1.nRegs) + 6 * t.1.gates.length)
      (stDelGate0 t.1 (off / t.1.gates.length) (off % t.1.gates.length),
        delGate0Dur t.1 (off % t.1.gates.length))) := by
    have hoff := Primrec.nat_sub.comp hc (Primrec.nat_add.comp (mulC 19 hK) (mulC 6 hG))
    exact (stDelGate0_primrec.comp (Primrec.fst.pair ((Primrec.nat_div.comp hoff hG).pair (Primrec.nat_mod.comp hoff hG)))).pair
      (delGate0Dur_primrec.comp Primrec.fst (Primrec.nat_mod.comp hoff hG))
  have hB6 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - (19 * (2 * t.1.nRegs) + 8 * t.1.gates.length)
      (stDelGate1 t.1 (off / t.1.gates.length) (off % t.1.gates.length),
        delGate1Dur t.1 (off % t.1.gates.length))) := by
    have hoff := Primrec.nat_sub.comp hc (Primrec.nat_add.comp (mulC 19 hK) (mulC 8 hG))
    exact (stDelGate1_primrec.comp (Primrec.fst.pair ((Primrec.nat_div.comp hoff hG).pair (Primrec.nat_mod.comp hoff hG)))).pair
      (delGate1Dur_primrec.comp Primrec.fst (Primrec.nat_mod.comp hoff hG))
  have hB7 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - (19 * (2 * t.1.nRegs) + 10 * t.1.gates.length)
      let pk := off / 3; let j := off % 3
      (stDelRelP t.1 (pk / (2 * t.1.nRegs)) (pk % (2 * t.1.nRegs)) j,
        delRelPDur t.1 (pk % (2 * t.1.nRegs)) j)) := by
    have hoff : Primrec (fun t : GateCircuit × ℕ => t.2 - (19 * (2 * t.1.nRegs) + 10 * t.1.gates.length)) :=
      Primrec.nat_sub.comp hc (Primrec.nat_add.comp (mulC 19 hK) (mulC 10 hG))
    have hpk : Primrec (fun t : GateCircuit × ℕ => (t.2 - (19 * (2 * t.1.nRegs) + 10 * t.1.gates.length)) / 3) :=
      Primrec.nat_div.comp hoff (Primrec.const 3)
    have hj : Primrec (fun t : GateCircuit × ℕ => (t.2 - (19 * (2 * t.1.nRegs) + 10 * t.1.gates.length)) % 3) :=
      Primrec.nat_mod.comp hoff (Primrec.const 3)
    have hp : Primrec (fun t : GateCircuit × ℕ => ((t.2 - (19 * (2 * t.1.nRegs) + 10 * t.1.gates.length)) / 3) / (2 * t.1.nRegs)) :=
      Primrec.nat_div.comp hpk hK
    have hk : Primrec (fun t : GateCircuit × ℕ => ((t.2 - (19 * (2 * t.1.nRegs) + 10 * t.1.gates.length)) / 3) % (2 * t.1.nRegs)) :=
      Primrec.nat_mod.comp hpk hK
    exact (stDelRelP_primrec.comp (Primrec.fst.pair (hp.pair (hk.pair hj)))).pair
      (delRelPDur_primrec.comp (Primrec.fst.pair (hk.pair hj)))
  have hB8 : Primrec (fun t : GateCircuit × ℕ =>
      let off := t.2 - (25 * (2 * t.1.nRegs) + 10 * t.1.gates.length)
      (stDelRelQ t.1 (off / (2 * t.1.nRegs)) (off % (2 * t.1.nRegs)),
        delRelQDur t.1 (off % (2 * t.1.nRegs)))) := by
    have hoff : Primrec (fun t : GateCircuit × ℕ => t.2 - (25 * (2 * t.1.nRegs) + 10 * t.1.gates.length)) :=
      Primrec.nat_sub.comp hc (Primrec.nat_add.comp (mulC 25 hK) (mulC 10 hG))
    exact (stDelRelQ_primrec.comp (Primrec.fst.pair ((Primrec.nat_div.comp hoff hK).pair (Primrec.nat_mod.comp hoff hK)))).pair
      (delRelQDur_primrec.comp Primrec.fst (Primrec.nat_mod.comp hoff hK))
  have hHi := Primrec.ite (ltP hc (Primrec.nat_add.comp (mulC 19 hK) (mulC 6 hG))) hB4
    (Primrec.ite (ltP hc (Primrec.nat_add.comp (mulC 19 hK) (mulC 8 hG))) hB5
    (Primrec.ite (ltP hc (Primrec.nat_add.comp (mulC 19 hK) (mulC 10 hG))) hB6
    (Primrec.ite (ltP hc (Primrec.nat_add.comp (mulC 25 hK) (mulC 10 hG))) hB7 hB8)))
  have hAll := Primrec.ite (ltP hc (mulC 4 hK)) hB0
    (Primrec.ite (ltP hc (mulC 7 hK)) hB1
    (Primrec.ite (ltP hc (mulC 15 hK)) hB2
    (Primrec.ite (ltP hc (mulC 19 hK)) hB3 hHi)))
  exact hAll.to₂.of_eq fun _ _ => rfl

private theorem optionBeq_primrec {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun x y : Option α => x == y) :=
  Primrec.beq.of_eq fun x y => by cases x <;> cases y <;> simp

private theorem findGateContConsumer_primrec : Primrec₂ findGateContConsumer := by
  unfold findGateContConsumer
  have hpred : Primrec₂ (fun (Cg : GateCircuit × ℕ) (g' : ℕ) =>
      Cg.1.gates[g']? == some (GateSpec.unary (.gateCont Cg.2))) :=
    (optionBeq_primrec.comp
      (Primrec.list_getElem?.comp (gcGates_primrec.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.option_some.comp (gateUnary_primrec.comp (originGateCont_primrec.comp
        (Primrec.snd.comp Primrec.fst))))).to₂
  exact (QueueComputability.listFind_primrec _ hpred).comp Primrec.id
    (Primrec.list_range.comp (Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst))) |>.to₂

private theorem findGateProbeConsumer_primrec : Primrec₂ findGateProbeConsumer := by
  have hC : Primrec (fun t : GateCircuit × ℕ => t.1) := Primrec.fst
  have hg : Primrec (fun t : GateCircuit × ℕ => t.2) := Primrec.snd
  have ho : Primrec (fun t : GateCircuit × ℕ => Origin.gateProbe t.2) := originGateProbe_primrec.comp hg
  have hp0 : Primrec₂ (fun (t : GateCircuit × ℕ) (g' : ℕ) =>
      match t.1.gates[g']? with
      | some (GateSpec.unary s) => s == Origin.gateProbe t.2
      | some (GateSpec.nor s0 _) => s0 == Origin.gateProbe t.2
      | _ => false) := by
    have h := Primrec.option_casesOn
      (Primrec.list_getElem?.comp (gcGates_primrec.comp (hC.comp Primrec.fst)) Primrec.snd)
      (Primrec.const false)
      (gateSpecCases_primrec (f := fun z : ((GateCircuit × ℕ) × ℕ) × GateSpec => z.2) Primrec.snd
        (Primrec.const false)
        (Primrec.beq.comp Primrec.snd (ho.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (ho.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂
    exact h.to₂.of_eq fun t g' => by cases t.1.gates[g']? with | none => rfl | some s => cases s <;> rfl
  have hf0 : Primrec (fun t : GateCircuit × ℕ =>
      (List.range t.1.gates.length).find? fun g' =>
        match t.1.gates[g']? with
        | some (GateSpec.unary s) => s == Origin.gateProbe t.2
        | some (GateSpec.nor s0 _) => s0 == Origin.gateProbe t.2
        | _ => false) :=
    (QueueComputability.listFind_primrec _ hp0).comp Primrec.id
      (Primrec.list_range.comp (Primrec.list_length.comp (gcGates_primrec.comp hC)))
  have hp1 : Primrec₂ (fun (t : GateCircuit × ℕ) (g' : ℕ) =>
      match t.1.gates[g']? with
      | some (GateSpec.nor _ s1) => s1 == Origin.gateProbe t.2
      | _ => false) := by
    have h := Primrec.option_casesOn
      (Primrec.list_getElem?.comp (gcGates_primrec.comp (hC.comp Primrec.fst)) Primrec.snd)
      (Primrec.const false)
      (gateSpecCases_primrec (f := fun z : ((GateCircuit × ℕ) × ℕ) × GateSpec => z.2) Primrec.snd
        (Primrec.const false)
        (Primrec.const false).to₂
        (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (ho.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂
    exact h.to₂.of_eq fun t g' => by cases t.1.gates[g']? with | none => rfl | some s => cases s <;> rfl
  have hf1 : Primrec (fun t : GateCircuit × ℕ =>
      (List.range t.1.gates.length).find? fun g' =>
        match t.1.gates[g']? with
        | some (GateSpec.nor _ s1) => s1 == Origin.gateProbe t.2
        | _ => false) :=
    (QueueComputability.listFind_primrec _ hp1).comp Primrec.id
      (Primrec.list_range.comp (Primrec.list_length.comp (gcGates_primrec.comp hC)))
  have hfMem : Primrec (fun t : GateCircuit × ℕ =>
      (List.range t.1.memOut.length).find? fun i => t.1.memOut[i]? == some t.2) :=
    (QueueComputability.listFind_primrec
      (fun (t : GateCircuit × ℕ) (i : ℕ) => t.1.memOut[i]? == some t.2)
      (optionBeq_primrec.comp
        (Primrec.list_getElem?.comp (gcMemOut_primrec.comp (hC.comp Primrec.fst)) Primrec.snd)
        (Primrec.option_some.comp (hg.comp Primrec.fst))).to₂).comp Primrec.id
      (Primrec.list_range.comp (Primrec.list_length.comp (gcMemOut_primrec.comp hC)))
  have hfRP : Primrec (fun t : GateCircuit × ℕ =>
      (List.range (3 * t.1.relPOut.length)).find? fun idx =>
        relPGateOf t.1 (idx / 3) (idx % 3) == t.2) :=
    (QueueComputability.listFind_primrec
      (fun (t : GateCircuit × ℕ) (idx : ℕ) => relPGateOf t.1 (idx / 3) (idx % 3) == t.2)
      (Primrec.beq.comp
        (relPGateOf_primrec.comp ((hC.comp Primrec.fst).pair
          ((Primrec.nat_div.comp Primrec.snd (Primrec.const 3)).pair
            (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3)))))
        (hg.comp Primrec.fst)).to₂).comp Primrec.id
      (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec.list_length.comp (gcRelPOut_primrec.comp hC))))
  have hfRQ : Primrec (fun t : GateCircuit × ℕ =>
      (List.range t.1.relQOut.length).find? fun k => t.1.relQOut[k]? == some t.2) :=
    (QueueComputability.listFind_primrec
      (fun (t : GateCircuit × ℕ) (k : ℕ) => t.1.relQOut[k]? == some t.2)
      (optionBeq_primrec.comp
        (Primrec.list_getElem?.comp (gcRelQOut_primrec.comp (hC.comp Primrec.fst)) Primrec.snd)
        (Primrec.option_some.comp (hg.comp Primrec.fst))).to₂).comp Primrec.id
      (Primrec.list_range.comp (Primrec.list_length.comp (gcRelQOut_primrec.comp hC)))
  have cG0 : Primrec Consumer.gate0 := consumerOf_primrec.comp Primrec.sumInl
  have cG1 : Primrec Consumer.gate1 := consumerOf_primrec.comp (Primrec.sumInr.comp Primrec.sumInl)
  have cMem : Primrec Consumer.mem := consumerOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))
  have cRP : Primrec₂ Consumer.relP :=
    (consumerOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)))).to₂
  have cRQ : Primrec Consumer.relQ :=
    consumerOf_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr)))
  have hCombine : Primrec (fun o : Option ℕ × Option ℕ × Option ℕ × Option ℕ × Option ℕ =>
      Option.casesOn (motive := fun _ => Option Consumer) o.1
        (Option.casesOn (motive := fun _ => Option Consumer) o.2.1
          (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.1
            (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.1
              (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.2 none (fun k => some (.relQ k)))
              (fun idx => some (.relP (idx / 3) (idx % 3))))
            (fun i => some (.mem i)))
          (fun g' => some (.gate1 g')))
        (fun g' => some (.gate0 g'))) := by
    have h5 : Primrec (fun o : Option ℕ × Option ℕ × Option ℕ × Option ℕ × Option ℕ =>
        Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.2 none (fun k => some (.relQ k))) :=
      Primrec.option_casesOn (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const (none : Option Consumer))
        (Primrec.option_some.comp (cRQ.comp Primrec.snd)).to₂
    have h4 : Primrec (fun o : Option ℕ × Option ℕ × Option ℕ × Option ℕ × Option ℕ =>
        Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.1
          (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.2 none (fun k => some (.relQ k)))
          (fun idx => some (.relP (idx / 3) (idx % 3)))) :=
      Primrec.option_casesOn (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) h5
        (Primrec.option_some.comp (cRP.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 3))
          (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3)))).to₂
    have h3 : Primrec (fun o : Option ℕ × Option ℕ × Option ℕ × Option ℕ × Option ℕ =>
        Option.casesOn (motive := fun _ => Option Consumer) o.2.2.1
          (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.1
            (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.2 none (fun k => some (.relQ k)))
            (fun idx => some (.relP (idx / 3) (idx % 3))))
          (fun i => some (.mem i))) :=
      Primrec.option_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) h4
        (Primrec.option_some.comp (cMem.comp Primrec.snd)).to₂
    have h2 : Primrec (fun o : Option ℕ × Option ℕ × Option ℕ × Option ℕ × Option ℕ =>
        Option.casesOn (motive := fun _ => Option Consumer) o.2.1
          (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.1
            (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.1
              (Option.casesOn (motive := fun _ => Option Consumer) o.2.2.2.2 none (fun k => some (.relQ k)))
              (fun idx => some (.relP (idx / 3) (idx % 3))))
            (fun i => some (.mem i)))
          (fun g' => some (.gate1 g'))) :=
      Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) h3
        (Primrec.option_some.comp (cG1.comp Primrec.snd)).to₂
    exact Primrec.option_casesOn Primrec.fst h2
      (Primrec.option_some.comp (cG0.comp Primrec.snd)).to₂
  have hAll := hCombine.comp (hf0.pair (hf1.pair (hfMem.pair (hfRP.pair hfRQ))))
  exact hAll.to₂.of_eq fun C g => by
    have hopt : ∀ (o0 o1 o2 o3 o4 : Option ℕ),
        Option.casesOn (motive := fun _ => Option Consumer) o0
          (Option.casesOn (motive := fun _ => Option Consumer) o1
            (Option.casesOn (motive := fun _ => Option Consumer) o2
              (Option.casesOn (motive := fun _ => Option Consumer) o3
                (Option.casesOn (motive := fun _ => Option Consumer) o4 none (fun k => some (.relQ k)))
                (fun idx => some (.relP (idx / 3) (idx % 3))))
              (fun i => some (.mem i)))
            (fun g' => some (.gate1 g')))
          (fun g' => some (.gate0 g')) =
        match o0 with
        | some g' => some (.gate0 g')
        | none =>
          match o1 with
          | some g' => some (.gate1 g')
          | none =>
            match o2 with
            | some i => some (.mem i)
            | none =>
              match o3 with
              | some idx => some (.relP (idx / 3) (idx % 3))
              | none =>
                match o4 with
                | some k => some (.relQ k)
                | none => none := by
      intro o0 o1 o2 o3 o4
      cases o0 with | some _ => rfl | none =>
      cases o1 with | some _ => rfl | none =>
      cases o2 with | some _ => rfl | none =>
      cases o3 with | some _ => rfl | none =>
      cases o4 <;> rfl
    exact hopt _ _ _ _ _

private theorem clsDelGate0_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => clsDelGate0 t.1 t.2.1 t.2.2) := by
  unfold clsDelGate0
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 38) hR) (Primrec.nat_mul.comp (Primrec.const 6) hG))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hG))
    (Primrec.snd.comp Primrec.snd)

private theorem clsDelGate1_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => clsDelGate1 t.1 t.2.1 t.2.2) := by
  unfold clsDelGate1
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 38) hR) (Primrec.nat_mul.comp (Primrec.const 8) hG))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hG))
    (Primrec.snd.comp Primrec.snd)

private theorem clsGateProbe_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => clsGateProbe t.1 t.2.1 t.2.2) := by
  unfold clsGateProbe
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 38) hR)
    (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hG)
        (Primrec.snd.comp Primrec.snd)))

private theorem clsGateIn0_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => clsGateIn0 t.1 t.2.1 t.2.2) :=
  Primrec.nat_add.comp clsGateProbe_primrec (Primrec.const 1)

private theorem clsGateIn1_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => clsGateIn1 t.1 t.2.1 t.2.2) :=
  Primrec.nat_add.comp clsGateProbe_primrec (Primrec.const 2)

private theorem clsDelRelP_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => clsDelRelP t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold clsDelRelP
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 38) hR) (Primrec.nat_mul.comp (Primrec.const 10) hG))
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 3)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

private theorem clsRelPIn_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => clsRelPIn t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold clsRelPIn
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) hR)
        (Primrec.nat_mul.comp (Primrec.const 4)
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.const 1))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

private theorem clsDelRelQ_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => clsDelRelQ t.1 t.2.1 t.2.2) := by
  unfold clsDelRelQ
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  have hG : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.gates.length) := Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 50) hR) (Primrec.nat_mul.comp (Primrec.const 10) hG))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR)))
    (Primrec.snd.comp Primrec.snd)

private theorem clsRelQIn_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => clsRelQIn t.1 t.2.1 t.2.2) := by
  unfold clsRelQIn
  have hR : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1.nRegs) := gcNRegs_primrec.comp Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 30) hR)
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hR))
          (Primrec.snd.comp Primrec.snd))))
    (Primrec.const 1)

private def followContStep (C : GateCircuit) (p : ℕ) (st : Option ℕ × List ℕ) : Option ℕ × List ℕ :=
  match st.1 with
  | none => (none, st.2)
  | some g =>
    match findGateContConsumer C g with
    | none => (none, st.2)
    | some g' => (some g', st.2 ++ [clsDelGate0 C p g', clsGateIn0 C p g'])

private theorem followContStep_none (C : GateCircuit) (p fuel : ℕ) (acc : List ℕ) :
    (followContStep C p)^[fuel] (none, acc) = (none, acc) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply, followContStep, ih]

private theorem followContStep_spec (C : GateCircuit) (p fuel g : ℕ) (acc : List ℕ) :
    ((followContStep C p)^[fuel] (some g, acc)).2 = acc ++ followCont C p fuel g := by
  induction fuel generalizing g acc with
  | zero => simp [followCont]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    have hstep : followContStep C p (some g, acc) =
        match findGateContConsumer C g with
        | none => (none, acc)
        | some g' => (some g', acc ++ [clsDelGate0 C p g', clsGateIn0 C p g']) := rfl
    rw [hstep]
    cases h : findGateContConsumer C g with
    | none =>
      rw [followContStep_none]
      simp [followCont, h]
    | some g' =>
      rw [ih g' (acc ++ [clsDelGate0 C p g', clsGateIn0 C p g'])]
      simp [followCont, h, List.append_assoc]

private theorem foldl_range_const {α : Type} (f : α → α) (n : ℕ) (x : α) :
    (List.range n).foldl (fun acc _ => f acc) x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply']

private theorem followContStep_primrec :
    Primrec (fun z : (GateCircuit × ℕ) × Option ℕ × List ℕ =>
      followContStep z.1.1 z.1.2 z.2) := by
  have h := Primrec.option_casesOn
    (Primrec.fst.comp Primrec.snd)
    ((Primrec.const (none : Option ℕ)).pair (Primrec.snd.comp Primrec.snd))
    (Primrec.option_casesOn
      (findGateContConsumer_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      ((Primrec.const (none : Option ℕ)).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      ((Primrec.option_some.comp Primrec.snd).pair
        (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_cons.comp
            (clsDelGate0_primrec.comp
              ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)))
            (Primrec.list_cons.comp
              (clsGateIn0_primrec.comp
                ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                  ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)))
              (Primrec.const []))))).to₂).to₂
  exact h.of_eq fun z => by
    unfold followContStep
    cases h1 : z.2.1 with
    | none => rfl
    | some g =>
      dsimp only
      cases h2 : findGateContConsumer z.1.1 g <;> rfl

private theorem followCont_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ => followCont t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hfold : Primrec (fun t : GateCircuit × ℕ × ℕ × ℕ =>
      (List.range t.2.2.1).foldl (fun acc _ => followContStep t.1 t.2.1 acc) (some t.2.2.2, ([] : List ℕ))) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      ((Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.const []))
      (followContStep_primrec.comp (((Primrec.fst.comp Primrec.fst).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair (Primrec.fst.comp Primrec.snd))).to₂
  exact (Primrec.snd.comp hfold).of_eq fun t => by
    rw [foldl_range_const, followContStep_spec]; simp

private theorem followProbe_primrec :
    Primrec (fun t : GateCircuit × ℕ × ℕ => followProbe t.1 t.2.1 t.2.2) := by
  have hC : Primrec (fun t : GateCircuit × ℕ × ℕ => t.1) := Primrec.fst
  have hp : Primrec (fun t : GateCircuit × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hg : Primrec (fun t : GateCircuit × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have hG0 : Primrec₂ (fun (t : GateCircuit × ℕ × ℕ) (g' : ℕ) =>
      match t.1.gates[g']? with
      | some (GateSpec.unary _) =>
        clsDelGate0 t.1 t.2.1 g' :: clsGateIn0 t.1 t.2.1 g' :: followCont t.1 t.2.1 (t.1.gates.length - g') g'
      | _ => [clsDelGate0 t.1 t.2.1 g', clsGateIn0 t.1 t.2.1 g']) := by
    have hC' : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ => z.1.1) := hC.comp Primrec.fst
    have hp' : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ => z.1.2.1) := hp.comp Primrec.fst
    have hg' : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ => z.2) := Primrec.snd
    have hpair : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ =>
        [clsDelGate0 z.1.1 z.1.2.1 z.2, clsGateIn0 z.1.1 z.1.2.1 z.2]) :=
      Primrec.list_cons.comp (clsDelGate0_primrec.comp (hC'.pair (hp'.pair hg')))
        (Primrec.list_cons.comp (clsGateIn0_primrec.comp (hC'.pair (hp'.pair hg'))) (Primrec.const []))
    have hunary : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ =>
        clsDelGate0 z.1.1 z.1.2.1 z.2 :: clsGateIn0 z.1.1 z.1.2.1 z.2 ::
          followCont z.1.1 z.1.2.1 (z.1.1.gates.length - z.2) z.2) :=
      Primrec.list_cons.comp (clsDelGate0_primrec.comp (hC'.pair (hp'.pair hg')))
        (Primrec.list_cons.comp (clsGateIn0_primrec.comp (hC'.pair (hp'.pair hg')))
          (followCont_primrec.comp (hC'.pair (hp'.pair
            ((Primrec.nat_sub.comp (Primrec.list_length.comp (gcGates_primrec.comp hC')) hg').pair hg')))))
    have hspec := Primrec.option_casesOn
      (Primrec.list_getElem?.comp (gcGates_primrec.comp hC') hg') hpair
      (gateSpecCases_primrec (f := fun w : ((GateCircuit × ℕ × ℕ) × ℕ) × GateSpec => w.2) Primrec.snd
        (hpair.comp Primrec.fst)
        (hunary.comp (Primrec.fst.comp Primrec.fst)).to₂
        (hpair.comp (Primrec.fst.comp Primrec.fst)).to₂).to₂
    exact hspec.to₂.of_eq fun t g' => by
      cases t.1.gates[g']? with | none => rfl | some s => cases s <;> rfl
  have hG1 : Primrec₂ (fun (t : GateCircuit × ℕ × ℕ) (g' : ℕ) =>
      [clsDelGate1 t.1 t.2.1 g', clsGateIn1 t.1 t.2.1 g']) :=
    (Primrec.list_cons.comp (clsDelGate1_primrec.comp ((hC.comp Primrec.fst).pair ((hp.comp Primrec.fst).pair Primrec.snd)))
      (Primrec.list_cons.comp (clsGateIn1_primrec.comp ((hC.comp Primrec.fst).pair ((hp.comp Primrec.fst).pair Primrec.snd)))
        (Primrec.const []))).to₂
  have hMem : Primrec₂ (fun (t : GateCircuit × ℕ × ℕ) (i : ℕ) =>
      let p' := 1 - t.2.1
      clsDelGate0 t.1 p' i :: clsGateIn0 t.1 p' i :: followCont t.1 p' (t.1.gates.length - i) i) := by
    have hC' : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ => z.1.1) := hC.comp Primrec.fst
    have hp' : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ => 1 - z.1.2.1) := Primrec.nat_sub.comp (Primrec.const 1) (hp.comp Primrec.fst)
    have hi : Primrec (fun z : (GateCircuit × ℕ × ℕ) × ℕ => z.2) := Primrec.snd
    exact (Primrec.list_cons.comp (clsDelGate0_primrec.comp (hC'.pair (hp'.pair hi)))
      (Primrec.list_cons.comp (clsGateIn0_primrec.comp (hC'.pair (hp'.pair hi)))
        (followCont_primrec.comp (hC'.pair (hp'.pair
          ((Primrec.nat_sub.comp (Primrec.list_length.comp (gcGates_primrec.comp hC')) hi).pair hi)))))).to₂
  have hRP : Primrec₂ (fun (t : GateCircuit × ℕ × ℕ) (kj : ℕ × ℕ) =>
      [clsDelRelP t.1 t.2.1 kj.1 kj.2, clsRelPIn t.1 t.2.1 kj.1 kj.2]) :=
    (Primrec.list_cons.comp (clsDelRelP_primrec.comp ((hC.comp Primrec.fst).pair ((hp.comp Primrec.fst).pair Primrec.snd)))
      (Primrec.list_cons.comp (clsRelPIn_primrec.comp ((hC.comp Primrec.fst).pair ((hp.comp Primrec.fst).pair Primrec.snd)))
        (Primrec.const []))).to₂
  have hRQ : Primrec₂ (fun (t : GateCircuit × ℕ × ℕ) (k : ℕ) =>
      [clsDelRelQ t.1 t.2.1 k, clsRelQIn t.1 t.2.1 k]) :=
    (Primrec.list_cons.comp (clsDelRelQ_primrec.comp ((hC.comp Primrec.fst).pair ((hp.comp Primrec.fst).pair Primrec.snd)))
      (Primrec.list_cons.comp (clsRelQIn_primrec.comp ((hC.comp Primrec.fst).pair ((hp.comp Primrec.fst).pair Primrec.snd)))
        (Primrec.const []))).to₂
  have h := Primrec.option_casesOn (findGateProbeConsumer_primrec.comp hC hg)
    (Primrec.const ([] : List ℕ))
    (consumerCases_primrec (f := fun z : (GateCircuit × ℕ × ℕ) × Consumer => z.2) Primrec.snd
      (hG0.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hG1.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hMem.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hRP.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hRQ.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact h.of_eq fun t => by
    unfold followProbe
    cases findGateProbeConsumer t.1 t.2.2 with
    | none => rfl
    | some c => cases c <;> rfl

private theorem dataStreams_primrec : Primrec dataStreams := by
  unfold dataStreams clsL clsDetC clsH
  have h2R : Primrec (fun C : GateCircuit => 2 * C.nRegs) := Primrec.nat_mul.comp (Primrec.const 2) gcNRegs_primrec
  exact Primrec.list_flatMap (Primrec.const (List.range 2))
    (Primrec.list_map (Primrec.list_range.comp (h2R.comp Primrec.fst))
      ((Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 900))
          (netE_primrec.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.list_cons.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const 3))
          (Primrec.list_cons.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8)
              (gcNRegs_primrec.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd))
            (Primrec.list_cons.comp
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
                (otherSide_primrec.comp Primrec.snd)) (Primrec.const 2))
              (Primrec.const []))))).to₂).to₂

private theorem relPProbeStreams_primrec : Primrec relPProbeStreams := by
  unfold relPProbeStreams clsRelPProbe clsP
  have h2R : Primrec (fun C : GateCircuit => 2 * C.nRegs) := Primrec.nat_mul.comp (Primrec.const 2) gcNRegs_primrec
  exact Primrec.list_flatMap (Primrec.const (List.range 2))
    (Primrec.list_map (Primrec.list_range.comp (h2R.comp Primrec.fst))
      ((Primrec.nat_sub.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 900))
              (netE_primrec.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.nat_mul.comp (Primrec.const 600) (netE_primrec.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.const 1)).pair
        (Primrec.list_cons.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14)
              (gcNRegs_primrec.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.nat_mul.comp (Primrec.const 4)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
                (h2R.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)))
          (Primrec.list_cons.comp
            (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const [])))).to₂).to₂

private theorem relQProbeStreams_primrec : Primrec relQProbeStreams := by
  unfold relQProbeStreams clsRelQProbe clsQ
  have h2R : Primrec (fun C : GateCircuit => 2 * C.nRegs) := Primrec.nat_mul.comp (Primrec.const 2) gcNRegs_primrec
  exact Primrec.list_flatMap (Primrec.const (List.range 2))
    (Primrec.list_map (Primrec.list_range.comp (h2R.comp Primrec.fst))
      ((Primrec.nat_sub.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 900))
              (netE_primrec.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.nat_mul.comp (Primrec.const 50) (netE_primrec.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.const 1)).pair
        (Primrec.list_cons.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 30)
              (gcNRegs_primrec.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
                (h2R.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)))
          (Primrec.list_cons.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const 1))
            (Primrec.const [])))).to₂).to₂

private theorem detProbeStreams_primrec : Primrec detProbeStreams := by
  unfold detProbeStreams detProbeRoute clsDetProbe
  have h2R : Primrec (fun C : GateCircuit => 2 * C.nRegs) := Primrec.nat_mul.comp (Primrec.const 2) gcNRegs_primrec
  have hElem : Primrec (fun z : (GateCircuit × ℕ) × ℕ =>
      (z.1.2 * 900 * netE z.1.1 + netE z.1.1 + 10,
        (8 * z.1.1.nRegs + 3 * z.2 + 1 + z.1.2) :: clsDelGate0 z.1.1 z.1.2 (z.1.1.nMem + z.2) ::
          clsGateIn0 z.1.1 z.1.2 (z.1.1.nMem + z.2) ::
          followCont z.1.1 z.1.2 (z.1.1.gates.length - (z.1.1.nMem + z.2)) (z.1.1.nMem + z.2))) := by
    have hC' : Primrec (fun z : (GateCircuit × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
    have hp' : Primrec (fun z : (GateCircuit × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
    have hk' : Primrec (fun z : (GateCircuit × ℕ) × ℕ => z.2) := Primrec.snd
    have hg' : Primrec (fun z : (GateCircuit × ℕ) × ℕ => z.1.1.nMem + z.2) :=
      Primrec.nat_add.comp (gcNMem_primrec.comp hC') hk'
    have hph := Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp hp' (Primrec.const 900)) (netE_primrec.comp hC'))
        (netE_primrec.comp hC'))
      (Primrec.const 10)
    have hdp := Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) (gcNRegs_primrec.comp hC'))
          (Primrec.nat_mul.comp (Primrec.const 3) hk'))
        (Primrec.const 1))
      hp'
    exact hph.pair (Primrec.list_cons.comp hdp
      (Primrec.list_cons.comp (clsDelGate0_primrec.comp (hC'.pair (hp'.pair hg')))
        (Primrec.list_cons.comp (clsGateIn0_primrec.comp (hC'.pair (hp'.pair hg')))
          (followCont_primrec.comp (hC'.pair (hp'.pair
            ((Primrec.nat_sub.comp (Primrec.list_length.comp (gcGates_primrec.comp hC')) hg').pair hg')))))))
  exact Primrec.list_flatMap (Primrec.const (List.range 2))
    (Primrec.list_map (Primrec.list_range.comp (h2R.comp Primrec.fst)) hElem.to₂).to₂

private theorem gateProbeStreams_primrec : Primrec gateProbeStreams := by
  unfold gateProbeStreams gateProbeRoute
  have hElem : Primrec (fun z : (GateCircuit × ℕ) × ℕ =>
      (z.1.2 * 900 * netE z.1.1 + gateBase z.1.1 z.2 + 5,
        clsGateProbe z.1.1 z.1.2 z.2 :: followProbe z.1.1 z.1.2 z.2)) := by
    have hC' : Primrec (fun z : (GateCircuit × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
    have hp' : Primrec (fun z : (GateCircuit × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
    have hg' : Primrec (fun z : (GateCircuit × ℕ) × ℕ => z.2) := Primrec.snd
    have hph := Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp hp' (Primrec.const 900)) (netE_primrec.comp hC'))
        (gateBase_primrec.comp hC' hg'))
      (Primrec.const 5)
    exact hph.pair (Primrec.list_cons.comp (clsGateProbe_primrec.comp (hC'.pair (hp'.pair hg')))
      (followProbe_primrec.comp (hC'.pair (hp'.pair hg'))))
  exact Primrec.list_flatMap (Primrec.const (List.range 2))
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp (gcGates_primrec.comp Primrec.fst)))
      hElem.to₂).to₂

private theorem compileStreams_primrec : Primrec compileStreams := by
  unfold compileStreams
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp dataStreams_primrec relPProbeStreams_primrec)
        relQProbeStreams_primrec)
      detProbeStreams_primrec)
    gateProbeStreams_primrec

private theorem compileNetwork_primrec : Primrec compileNetwork := by
  unfold compileNetwork numClasses
  have hClock := Primrec.nat_mul.comp (Primrec.const 100) netE_primrec
  have hNumCls := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 54) gcNRegs_primrec)
    (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.list_length.comp gcGates_primrec))
  have hClasses := Primrec.list_map (Primrec.list_range.comp hNumCls) classInfo_primrec
  exact hClock.pair (hClasses.pair compileStreams_primrec)

/-! ### 7. Main computability theorem -/

theorem compile_computable (c : Code) :
    Computable (fun n => compileNetwork (lowerSLP (controllerSLP (compileProg c n)))) :=
  (compileNetwork_primrec.comp
    (lowerSLP_primrec.comp
      (controllerSLP_primrec.comp
        (compileProg_primrec c)))).to_comp

#print axioms compile_computable

end QueueCircuit
