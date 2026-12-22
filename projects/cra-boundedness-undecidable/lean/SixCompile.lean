import SixRows
import SixParse
import Solution

namespace SixCompile

open BinaryCRA Challenge RegexDFA SixRows SixTable SixUpdates
open Solution (stepTable accTable prefixStepNat prefixAcceptNat prefixStepNat_eq prefixAcceptNat_eq
  primrec_prefixStepNat primrec_prefixAcceptNat)

/-- Only the register update and the two state coordinates are stored. -/
def edgeInfo (s : SixBits.Config 1) (ok b : Bool) : ℕ × ℕ × List (Expr 6) :=
  let (r, a) := stubStep s ok b
  (tag (shape r), pc r, update a)

def edgeTable (ok b : Bool) := shapes.map fun s => edgeInfo s ok b
def outTable := shapes.map fun s => (SixBits.out s).expr

def edgeLookup (ok b : Bool) (i : ℕ) : ℕ × ℕ × List (Expr 6) :=
  if ok then (edgeTable true b).getD i (0, 0, []) else (edgeTable false b).getD i (0, 0, [])

private theorem lookup_eq {α : Type} (f : SixBits.Config 1 → α) (d : α) {i : ℕ}
    (hi : i < width) : (shapes.map f).getD i d = f (untag i) := by
  have hl : i < shapes.length := hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, untag]

theorem edgeLookup_eq (ok b : Bool) {i : ℕ} (hi : i < width) :
    edgeLookup ok b i = edgeInfo (untag i) ok b := by
  cases ok <;> exact lookup_eq _ _ hi

def target (steps : List ℕ) (d k q req : ℕ) : ℕ :=
  if req = 0 then 0 else if req = 1 then q else prefixStepNat steps d k q (req - 2)

private theorem target_eq (D : OpDFA) (k : ℕ) (hk : 0 < k)
    (q : Fin (prefixDFA D k hk).size) (req : Fin 8) :
    target (stepTable D) D.size k q.val req.val = (resolve (prefixDFA D k hk) q req).val := by
  by_cases h0 : req.val = 0
  · simp [target, resolve, h0]
  by_cases h1 : req.val = 1
  · simp [target, resolve, h1]
  simp only [target, resolve, h0, h1, ite_false]
  exact prefixStepNat_eq D k hk q.isLt (by have := req.isLt; omega)

def rawEdge (steps : List ℕ) (acc : List Bool) (d : ℕ) (b : Bool) (k i : ℕ) : Edge 6 :=
  let q := i / width
  let data := edgeLookup (prefixAcceptNat acc d k q) b (i % width)
  (target steps d k q data.2.1 * width + data.1, data.2.2)

def rawRow (steps : List ℕ) (acc : List Bool) (d k i : ℕ) : Row 6 :=
  (rawEdge steps acc d false k i, rawEdge steps acc d true k i,
    outTable.getD (i % width) SixUpdates.zeroOutput)

def raw (steps : List ℕ) (acc : List Bool) (d k : ℕ) : Code 6 :=
  (List.range ((k + d + 1) * width)).map (rawRow steps acc d k)

private theorem rawEdge_eq (D : OpDFA) (k : ℕ) (hk : 0 < k) (b : Bool)
    (i : Fin ((prefixDFA D k hk).size * width)) :
    rawEdge (stepTable D) (accTable D) D.size b k i.val =
      (controller (prefixDFA D k hk)).edge i b := by
  change (let data := edgeLookup (prefixAcceptNat (accTable D) D.size k (address i).val)
            b (i.val % width)
          (target (stepTable D) D.size k (address i).val data.2.1 * width + data.1, data.2.2)) = _
  rw [prefixAcceptNat_eq D k hk (address i).isLt, edgeLookup_eq _ _ (Nat.mod_lt _ width_pos)]
  unfold edgeInfo Controller.edge controller SixRows.move
  cases h : stubStep (untag (i.val % width)) ((prefixDFA D k hk).accept (address i)) b with
  | mk r a =>
    simp only [pack, h]
    rw [target_eq D k hk (address i) ⟨pc r, pc_lt (by decide) r⟩]

private theorem rawRow_eq (D : OpDFA) (k : ℕ) (hk : 0 < k)
    (i : Fin ((prefixDFA D k hk).size * width)) :
    rawRow (stepTable D) (accTable D) D.size k i.val =
      (controller (prefixDFA D k hk)).row i := by
  unfold rawRow Controller.row
  rw [rawEdge_eq D k hk false i, rawEdge_eq D k hk true i]
  unfold outTable
  rw [lookup_eq _ _ (Nat.mod_lt i.val width_pos)]
  rfl

theorem raw_eq (D : OpDFA) (k : ℕ) (hk : 0 < k) :
    raw (stepTable D) (accTable D) D.size k = (controller (prefixDFA D k hk)).code := by
  have hfin (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  unfold raw Controller.code
  change (List.range ((prefixDFA D k hk).size * width)).map _ = _
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ => rawRow_eq D k hk i

private theorem primrec_lookup {α β} [Primcodable α] [Primcodable β] (xs : List β) (d : β)
    {f : α → ℕ} (hf : Primrec f) : Primrec fun a => xs.getD (f a) d :=
  (Primrec.list_getD d).comp (Primrec.const xs) hf

private theorem primrec_rawEdge (steps : List ℕ) (acc : List Bool) (d : ℕ) (b : Bool) :
    Primrec₂ (rawEdge steps acc d b) := by
  let q : ℕ × ℕ → ℕ := fun a => a.2 / width
  let i : ℕ × ℕ → ℕ := fun a => a.2 % width
  have hk : Primrec (fun a : ℕ × ℕ => a.1) := Primrec.fst
  have hq : Primrec q := Primrec.nat_div.comp Primrec.snd (Primrec.const width)
  have hi : Primrec i := Primrec.nat_mod.comp Primrec.snd (Primrec.const width)
  let data : ℕ × ℕ → ℕ × ℕ × List (Expr 6) :=
    fun a => edgeLookup (prefixAcceptNat acc d a.1 (q a)) b (i a)
  have hd : Primrec data := by
    unfold data edgeLookup
    exact (Primrec.cond (primrec_prefixAcceptNat acc d hk hq)
      (primrec_lookup (edgeTable true b) _ hi) (primrec_lookup (edgeTable false b) _ hi)).of_eq
      (fun a => by cases prefixAcceptNat acc d a.1 (q a) <;> rfl)
  have hr : Primrec (fun a => (data a).2.1) := Primrec.fst.comp (Primrec.snd.comp hd)
  have ht : Primrec (fun a => target steps d a.1 (q a) (data a).2.1) := by
    unfold target
    exact Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hq
        (primrec_prefixStepNat steps d hk hq (Primrec.nat_sub.comp hr (Primrec.const 2))))
  exact Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp ht (Primrec.const width))
    (Primrec.fst.comp hd)) (Primrec.snd.comp (Primrec.snd.comp hd))

theorem primrec_raw (steps : List ℕ) (acc : List Bool) (d : ℕ) : Primrec (raw steps acc d) := by
  unfold raw
  apply Primrec.list_map
  · exact Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const d)) (Primrec.const 1)) (Primrec.const width))
  · exact Primrec.pair (primrec_rawEdge steps acc d false)
      (Primrec.pair (primrec_rawEdge steps acc d true) (primrec_lookup outTable _
        (Primrec.nat_mod.comp Primrec.snd (Primrec.const width))))

def compile (D : OpDFA) (z : ℕ) : Code 6 :=
  raw (stepTable D) (accTable D) D.size (2 ^ z)

theorem compile_eq (D : OpDFA) (z : ℕ) :
    compile D z = (controller (prefixDFA D (2 ^ z) (Nat.two_pow_pos z))).code :=
  raw_eq D _ (Nat.two_pow_pos z)

theorem compile_admissible (D : OpDFA) (z : ℕ) : Admissible (compile D z) := by
  rw [compile_eq]
  exact Controller.admissible _ (size_pos _)

theorem computable_compile (D : OpDFA) : Computable (compile D) :=
  ((primrec_raw (stepTable D) (accTable D) D.size).comp Solution.primrec_two_pow).to_comp

theorem integer_bound (D : OpDFA) (z : ℕ) {t : ℤ} (h0 : 0 ≤ t)
    (ht : ∀ m, SixTrials.LegalLength
        (SixParse.language (prefixDFA D (2 ^ z) (Nat.two_pow_pos z))) m → (m : ℤ) ≤ t)
    (w : List Bool) : cost (compile D z) w ≤ (t : Value) := by
  rw [compile_eq, SixRows.cost_int]
  exact SixParse.bit_bound _ w h0 ht

/-- The length-one loading prefix accepts `inc false` and sends the other
    letters to the sink. A keep request does not consume a DFA letter. -/
theorem request_controls :
    target [] 1 1 2 0 = 0 ∧ target [] 1 1 2 1 = 2 ∧
    target [] 1 1 0 2 = 1 ∧ target [] 1 1 0 3 = 2 := by decide

end SixCompile

#print axioms SixCompile.compile_eq
#print axioms SixCompile.compile_admissible
#print axioms SixCompile.computable_compile
#print axioms SixCompile.integer_bound
#print axioms SixCompile.request_controls
