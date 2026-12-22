import CircuitIR
import HardnessSource

/-! Compiles every `Nat.Primrec` function and every `Nat.Partrec.Code` halting
problem (`HardnessSource.acceptsWithin`) into a well-formed `FinProg` with a
monotone clock register (`reg 1`). The resulting family `compileProg c n`
prepends `n` `INC 0` instructions to a fixed program body `bodyCode c`
independent of `n`, making `compileProg c` trivially primitive recursive. -/

namespace QueueCircuit

open QueueController
open Nat.Partrec (Code)

abbrev Prog := List (Instr ℕ ℕ)

/-! ### 1. Relocatable instruction-block semantics -/

abbrev upd (regs : ℕ → ℕ) (r val : ℕ) : ℕ → ℕ :=
  fun x => if x = r then val else regs x

@[simp] theorem upd_self (regs : ℕ → ℕ) (r val : ℕ) : upd regs r val r = val := by
  simp [upd]

@[simp] theorem upd_other (regs : ℕ → ℕ) {r x : ℕ} (h : x ≠ r) (val : ℕ) :
    upd regs r val x = regs x := by
  simp [upd, h]

theorem upd_id (regs : ℕ → ℕ) (r : ℕ) : upd regs r (regs r) = regs := by
  funext x; by_cases h : x = r <;> simp [upd, h]

theorem upd_upd_same (regs : ℕ → ℕ) (r v1 v2 : ℕ) :
    upd (upd regs r v1) r v2 = upd regs r v2 := by
  funext x; by_cases h : x = r <;> simp [upd, h]

theorem upd_upd_comm (regs : ℕ → ℕ) {r1 r2 : ℕ} (h : r1 ≠ r2) (v1 v2 : ℕ) :
    upd (upd regs r1 v1) r2 v2 = upd (upd regs r2 v2) r1 v1 := by
  funext x; by_cases h1 : x = r1 <;> by_cases h2 : x = r2 <;> simp_all [upd]

def codeStep (code : Prog) (s : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  match code[s.1]?.getD .halt with
  | .halt => s
  | .inc addr next => (next, upd s.2 addr (s.2 addr + 1))
  | .dec addr nextPos nextZero =>
    if s.2 addr = 0 then (nextZero, s.2)
    else (nextPos, upd s.2 addr (s.2 addr - 1))

def shiftInstr (off : ℕ) : Instr ℕ ℕ → Instr ℕ ℕ
  | .halt => .halt
  | .inc r next => .inc r (off + next)
  | .dec r sp sz => .dec r (off + sp) (off + sz)

def shiftProg (off : ℕ) (p : Prog) : Prog :=
  p.map (shiftInstr off)

def SubWF (nRegs : ℕ) (p : Prog) : Prop :=
  ∀ i < p.length, match p[i]?.getD .halt with
    | .halt => True
    | .inc r next => r < nRegs ∧ next ≤ p.length
    | .dec r sp sz => r < nRegs ∧ sp ≤ p.length ∧ sz ≤ p.length

def RunsTo (p : Prog) (regs regs' : ℕ → ℕ) : Prop :=
  ∃ k, (codeStep p)^[k] (0, regs) = (p.length, regs') ∧
       ∀ j < k, ((codeStep p)^[j] (0, regs)).1 < p.length

def seq (p1 p2 : Prog) : Prog :=
  p1 ++ shiftProg p1.length p2

@[simp] theorem shiftProg_length (off : ℕ) (p : Prog) :
    (shiftProg off p).length = p.length := by
  simp [shiftProg]

@[simp] theorem seq_length (p1 p2 : Prog) :
    (seq p1 p2).length = p1.length + p2.length := by
  simp [seq]

theorem subWF_mono {n1 n2 : ℕ} {p : Prog} (h : n1 ≤ n2) (hw : SubWF n1 p) :
    SubWF n2 p := by
  intro i hi
  have hi1 := hw i hi
  cases hget : p[i]?.getD .halt with
  | halt => trivial
  | inc r next => rw [hget] at hi1; exact ⟨by omega, hi1.2⟩
  | dec r sp sz => rw [hget] at hi1; exact ⟨by omega, hi1.2.1, hi1.2.2⟩

theorem subWF_nil (nRegs : ℕ) : SubWF nRegs [] := by
  intro i hi; simp at hi

theorem subWF_seq {nRegs : ℕ} {p1 p2 : Prog} (h1 : SubWF nRegs p1) (h2 : SubWF nRegs p2) :
    SubWF nRegs (seq p1 p2) := by
  intro i hi
  rw [seq_length] at hi
  by_cases hlt : i < p1.length
  · have hget : (seq p1 p2)[i]? = p1[i]? := by
      unfold seq; rw [List.getElem?_append_left hlt]
    rw [hget]
    have hi1 := h1 i hlt
    cases h : p1[i]?.getD .halt with
    | halt => trivial
    | inc r next => rw [h] at hi1; exact ⟨hi1.1, by simp [seq]; omega⟩
    | dec r sp sz => rw [h] at hi1; exact ⟨hi1.1, by simp [seq]; omega, by simp [seq]; omega⟩
  · have hlt2 : i - p1.length < p2.length := by omega
    have hget : (seq p1 p2)[i]? = some (shiftInstr p1.length (p2[i - p1.length]?.getD .halt)) := by
      unfold seq
      rw [List.getElem?_append_right (by omega), shiftProg, List.getElem?_map,
        List.getElem?_eq_getElem hlt2]
      simp
    rw [hget]; dsimp only [Option.getD_some]
    have hi2 := h2 (i - p1.length) hlt2
    cases h : p2[i - p1.length]?.getD .halt with
    | halt => trivial
    | inc r next =>
      rw [h] at hi2; dsimp only [shiftInstr]
      exact ⟨hi2.1, by simp [seq]; omega⟩
    | dec r sp sz =>
      rw [h] at hi2; dsimp only [shiftInstr]
      exact ⟨hi2.1, by simp [seq]; omega, by simp [seq]; omega⟩

theorem exec_embed {code p : Prog} {off : ℕ}
    (hsub : ∀ i < p.length, code[off + i]? = some (shiftInstr off (p[i]?.getD .halt)))
    {pc : ℕ} {regs : ℕ → ℕ} {k : ℕ}
    (hlt : ∀ j < k, ((codeStep p)^[j] (pc, regs)).1 < p.length) :
    (codeStep code)^[k] (off + pc, regs) =
      (off + ((codeStep p)^[k] (pc, regs)).1, ((codeStep p)^[k] (pc, regs)).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hltK : ∀ j < k, ((codeStep p)^[j] (pc, regs)).1 < p.length :=
      fun j hj => hlt j (Nat.lt_succ_of_lt hj)
    have hpcK : ((codeStep p)^[k] (pc, regs)).1 < p.length := hlt k (Nat.lt_succ_self k)
    rw [ih hltK]
    set s := (codeStep p)^[k] (pc, regs)
    unfold codeStep
    rw [hsub s.1 hpcK]; dsimp only [Option.getD_some]
    cases p[s.1]?.getD .halt with
    | halt => rfl
    | inc addr next => rfl
    | dec addr sp sz =>
      dsimp only [shiftInstr]
      by_cases h0 : s.2 addr = 0 <;> simp [h0]

theorem runsTo_nil (regs : ℕ → ℕ) : RunsTo [] regs regs :=
  ⟨0, rfl, fun _ hj => by omega⟩

theorem runsTo_seq {p1 p2 : Prog} {r0 r1 r2 : ℕ → ℕ}
    (h1 : RunsTo p1 r0 r1) (h2 : RunsTo p2 r1 r2) :
    RunsTo (seq p1 p2) r0 r2 := by
  obtain ⟨k1, hk1, hlt1⟩ := h1
  obtain ⟨k2, hk2, hlt2⟩ := h2
  have hsub1 : ∀ i < p1.length, (seq p1 p2)[0 + i]? = some (shiftInstr 0 (p1[i]?.getD .halt)) := by
    intro i hi
    have hsi : ∀ ins, shiftInstr 0 ins = ins := fun ins => by cases ins <;> simp [shiftInstr]
    unfold seq
    rw [Nat.zero_add, List.getElem?_append_left hi, hsi, List.getElem?_eq_getElem hi]
    simp
  have hsub2 : ∀ i < p2.length, (seq p1 p2)[p1.length + i]? = some (shiftInstr p1.length (p2[i]?.getD .halt)) := by
    intro i hi
    unfold seq
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      shiftProg, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp
  have he1 := exec_embed (code := seq p1 p2) (p := p1) (off := 0) hsub1 hlt1
  simp only [Nat.zero_add] at he1
  rw [hk1] at he1
  have he2 := exec_embed (code := seq p1 p2) (p := p2) (off := p1.length) hsub2 hlt2
  simp only [Nat.add_zero] at he2
  rw [hk2] at he2
  refine ⟨k1 + k2, ?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, he1, he2, seq_length]
  · intro j hj
    by_cases hj1 : j < k1
    · have hltJ : ∀ t < j, ((codeStep p1)^[t] (0, r0)).1 < p1.length :=
        fun t ht => hlt1 t (Nat.lt_trans ht hj1)
      have heJ := exec_embed (code := seq p1 p2) (p := p1) (off := 0) hsub1 hltJ
      simp only [Nat.zero_add] at heJ
      rw [heJ, seq_length]
      have := hlt1 j hj1; omega
    · have hj2 : j - k1 < k2 := by omega
      have hltJ : ∀ t < j - k1, ((codeStep p2)^[t] (0, r1)).1 < p2.length :=
        fun t ht => hlt2 t (Nat.lt_trans ht hj2)
      have heJ := exec_embed (code := seq p1 p2) (p := p2) (off := p1.length) hsub2 hltJ
      simp only [Nat.add_zero] at heJ
      have hsplit : j = (j - k1) + k1 := by omega
      rw [hsplit, Function.iterate_add_apply, he1, heJ, seq_length]
      have := hlt2 (j - k1) hj2; omega

theorem runsTo_congr {p : Prog} {r0 r1 r2 : ℕ → ℕ}
    (h : RunsTo p r0 r1) (heq : r1 = r2) : RunsTo p r0 r2 := by
  rwa [← heq]

/-! ### 2. Primitive macros -/

def incProg (a : ℕ) : Prog := [.inc a 1]

theorem subWF_incProg {nRegs a : ℕ} (ha : a < nRegs) : SubWF nRegs (incProg a) := by
  intro i hi
  have hi0 : i = 0 := by simp [incProg] at hi; omega
  subst hi0; simp [incProg, ha]

theorem runsTo_incProg (a : ℕ) (regs : ℕ → ℕ) :
    RunsTo (incProg a) regs (upd regs a (regs a + 1)) := by
  refine ⟨1, ?_, fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; simp [incProg]⟩
  simp [incProg, codeStep]

def clearProg (a : ℕ) : Prog := [.dec a 0 1]

theorem subWF_clearProg {nRegs a : ℕ} (ha : a < nRegs) : SubWF nRegs (clearProg a) := by
  intro i hi
  have hi0 : i = 0 := by simp [clearProg] at hi; omega
  subst hi0; simp [clearProg, ha]

theorem runsTo_clearProg (a : ℕ) (regs : ℕ → ℕ) :
    RunsTo (clearProg a) regs (upd regs a 0) := by
  suffices ∀ n (r : ℕ → ℕ), r a = n → RunsTo (clearProg a) r (upd r a 0) from
    this (regs a) regs rfl
  intro n
  induction n with
  | zero =>
    intro r hr
    refine ⟨1, ?_, fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; simp [clearProg]⟩
    simp only [Function.iterate_one, clearProg, codeStep, List.getElem?_cons_zero, Option.getD_some,
      hr, ↓reduceIte, List.length_singleton]
    exact congrArg (1, ·) (by rw [← hr, upd_id])
  | succ n ih =>
    intro r hr
    have hstep : codeStep (clearProg a) (0, r) = (0, upd r a n) := by
      simp [clearProg, codeStep, hr]
    obtain ⟨k, hk, hlt⟩ := ih (upd r a n) (by simp)
    rw [upd_upd_same] at hk
    refine ⟨k + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep, hk]
    · intro j hj
      cases j with
      | zero => simp [clearProg]
      | succ j => rw [Function.iterate_succ_apply, hstep]; exact hlt j (by omega)

def moveAddProg (a b : ℕ) : Prog := [.dec a 1 2, .inc b 0]

theorem subWF_moveAddProg {nRegs a b : ℕ} (ha : a < nRegs) (hb : b < nRegs) :
    SubWF nRegs (moveAddProg a b) := by
  intro i hi
  simp [moveAddProg] at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [moveAddProg, ha, hb]

theorem runsTo_moveAddProg {a b : ℕ} (hab : a ≠ b) (regs : ℕ → ℕ) :
    RunsTo (moveAddProg a b) regs (upd (upd regs a 0) b (regs b + regs a)) := by
  suffices ∀ n (r : ℕ → ℕ), r a = n →
      RunsTo (moveAddProg a b) r (upd (upd r a 0) b (r b + n)) from
    this (regs a) regs rfl
  intro n
  induction n with
  | zero =>
    intro r hr
    refine ⟨1, ?_, fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; simp [moveAddProg]⟩
    simp only [Function.iterate_one, moveAddProg, codeStep, List.getElem?_cons_zero, Option.getD_some,
      hr, ↓reduceIte, List.length_cons, Nat.add_zero]
    exact congrArg (2, ·) (by rw [← hr, upd_id, upd_id])
  | succ n ih =>
    intro r hr
    let r1 := upd r a n
    let r2 := upd r1 b (r b + 1)
    have hs1 : codeStep (moveAddProg a b) (0, r) = (1, r1) := by
      simp [moveAddProg, codeStep, hr, r1]
    have hs2 : codeStep (moveAddProg a b) (1, r1) = (0, r2) := by
      simp [moveAddProg, codeStep, r2, r1, hab.symm]
    obtain ⟨k, hk, hlt⟩ := ih r2 (by simp [r2, r1, hab])
    have heq : upd (upd r2 a 0) b (r2 b + n) = upd (upd r a 0) b (r b + (n + 1)) := by
      funext x
      by_cases hxb : x = b
      · subst hxb; simp [r2, r1, upd]; omega
      · by_cases hxa : x = a
        · subst hxa; simp [r2, upd, hxb]
        · simp [r2, r1, upd, hxb, hxa]
    rw [heq] at hk
    refine ⟨k + 2, ?_, ?_⟩
    · rw [show k + 2 = k + 1 + 1 by omega, Function.iterate_succ_apply, hs1,
        Function.iterate_succ_apply, hs2, hk]
    · intro j hj
      cases j with
      | zero => simp [moveAddProg]
      | succ j =>
        cases j with
        | zero =>
          change (codeStep (moveAddProg a b) (0, r)).1 < (moveAddProg a b).length
          rw [hs1]; simp [moveAddProg]
        | succ j =>
          rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2]
          exact hlt j (by omega)

def moveAdd2Prog (a b c : ℕ) : Prog := [.dec a 1 3, .inc b 2, .inc c 0]

theorem subWF_moveAdd2Prog {nRegs a b c : ℕ} (ha : a < nRegs) (hb : b < nRegs) (hc : c < nRegs) :
    SubWF nRegs (moveAdd2Prog a b c) := by
  intro i hi
  simp [moveAdd2Prog] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [moveAdd2Prog, ha, hb, hc]

theorem runsTo_moveAdd2Prog {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (regs : ℕ → ℕ) :
    RunsTo (moveAdd2Prog a b c) regs
      (upd (upd (upd regs a 0) b (regs b + regs a)) c (regs c + regs a)) := by
  suffices ∀ n (r : ℕ → ℕ), r a = n →
      RunsTo (moveAdd2Prog a b c) r
        (upd (upd (upd r a 0) b (r b + n)) c (r c + n)) from
    this (regs a) regs rfl
  intro n
  induction n with
  | zero =>
    intro r hr
    refine ⟨1, ?_, fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; simp [moveAdd2Prog]⟩
    simp only [Function.iterate_one, moveAdd2Prog, codeStep, List.getElem?_cons_zero, Option.getD_some,
      hr, ↓reduceIte, List.length_cons, Nat.add_zero]
    exact congrArg (3, ·) (by rw [← hr, upd_id, upd_id, upd_id])
  | succ n ih =>
    intro r hr
    let r1 := upd r a n
    let r2 := upd r1 b (r b + 1)
    let r3 := upd r2 c (r c + 1)
    have hs1 : codeStep (moveAdd2Prog a b c) (0, r) = (1, r1) := by
      simp [moveAdd2Prog, codeStep, hr, r1]
    have hs2 : codeStep (moveAdd2Prog a b c) (1, r1) = (2, r2) := by
      simp [moveAdd2Prog, codeStep, r2, r1, hab.symm]
    have hs3 : codeStep (moveAdd2Prog a b c) (2, r2) = (0, r3) := by
      simp [moveAdd2Prog, codeStep, r3, r2, r1, upd, hac.symm, hbc.symm]
    obtain ⟨k, hk, hlt⟩ := ih r3 (by simp [r3, r2, r1, hab, hac])
    have heq : upd (upd (upd r3 a 0) b (r3 b + n)) c (r3 c + n) =
        upd (upd (upd r a 0) b (r b + (n + 1))) c (r c + (n + 1)) := by
      funext x
      by_cases hxc : x = c
      · subst hxc; simp [r3, r2, r1, upd]; omega
      · by_cases hxb : x = b
        · subst hxb; simp [r3, r2, r1, upd, hxc]; omega
        · by_cases hxa : x = a
          · subst hxa; simp [r3, upd, hxb, hxc]
          · simp [r3, r2, r1, upd, hxa, hxb, hxc]
    rw [heq] at hk
    refine ⟨k + 3, ?_, ?_⟩
    · rw [show k + 3 = k + 1 + 1 + 1 by omega, Function.iterate_succ_apply, hs1,
        Function.iterate_succ_apply, hs2, Function.iterate_succ_apply, hs3, hk]
    · intro j hj
      cases j with
      | zero => simp [moveAdd2Prog]
      | succ j =>
        cases j with
        | zero =>
          change (codeStep (moveAdd2Prog a b c) (0, r)).1 < (moveAdd2Prog a b c).length
          rw [hs1]; simp [moveAdd2Prog]
        | succ j =>
          cases j with
          | zero => rw [Function.iterate_succ_apply, hs1, Function.iterate_one, hs2]; simp [moveAdd2Prog]
          | succ j =>
            rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2,
              Function.iterate_succ_apply, hs3]
            exact hlt j (by omega)

/-- Copy `a` into `b` (adding to `b`), preserving `a`, using zero scratch `tmp`. -/
def copyAddProg (a b tmp : ℕ) : Prog :=
  seq (moveAdd2Prog a b tmp) (moveAddProg tmp a)

theorem subWF_copyAddProg {nRegs a b tmp : ℕ} (ha : a < nRegs) (hb : b < nRegs) (ht : tmp < nRegs) :
    SubWF nRegs (copyAddProg a b tmp) :=
  subWF_seq (subWF_moveAdd2Prog ha hb ht) (subWF_moveAddProg ht ha)

theorem runsTo_copyAddProg {a b tmp : ℕ} (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    {regs : ℕ → ℕ} (ht0 : regs tmp = 0) :
    RunsTo (copyAddProg a b tmp) regs (upd regs b (regs b + regs a)) := by
  have h1 := runsTo_moveAdd2Prog hab hat hbt regs
  let r1 := upd (upd (upd regs a 0) b (regs b + regs a)) tmp (regs tmp + regs a)
  have h2 := runsTo_moveAddProg hat.symm r1
  refine runsTo_congr (runsTo_seq h1 h2) ?_
  funext x
  by_cases hxa : x = a
  · subst hxa; simp [r1, upd, hab, hat, ht0]
  · by_cases hxt : x = tmp
    · subst hxt; simp [r1, upd, hxa, hbt.symm, ht0]
    · by_cases hxb : x = b
      · subst hxb; simp [r1, upd, hxa, hxt]
      · simp [r1, upd, hxa, hxt, hxb]

/-! ### 3. Control-flow combinators (`ifNzProg` and `repeatProg` using `z0 = 2`) -/

def ifNzProg (flag : ℕ) (pThen pElse : Prog) : Prog :=
  [.dec flag 1 (pThen.length + 3), .dec flag 1 2] ++
  shiftProg 2 pThen ++
  [.dec 2 (pThen.length + pElse.length + 3) (pThen.length + pElse.length + 3)] ++
  shiftProg (pThen.length + 3) pElse

@[simp] theorem ifNzProg_length (flag : ℕ) (pThen pElse : Prog) :
    (ifNzProg flag pThen pElse).length = pThen.length + pElse.length + 3 := by
  simp [ifNzProg]; omega

theorem subWF_ifNzProg {nRegs flag : ℕ} {pThen pElse : Prog}
    (h2 : 2 < nRegs) (hf : flag < nRegs)
    (ht : SubWF nRegs pThen) (he : SubWF nRegs pElse) :
    SubWF nRegs (ifNzProg flag pThen pElse) := by
  intro i hi
  rw [ifNzProg_length] at hi
  by_cases h0 : i = 0
  · subst h0; simp [ifNzProg, hf]
  · by_cases h1 : i = 1
    · subst h1; simp [ifNzProg, hf]
    · by_cases hT : i < pThen.length + 2
      · have hidx : i - 2 < pThen.length := by omega
        have hget : (ifNzProg flag pThen pElse)[i]? =
            some (shiftInstr 2 (pThen[i - 2]?.getD .halt)) := by
          unfold ifNzProg
          rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [List.getElem?_append_left (by simp; omega), shiftProg, List.getElem?_map,
            List.getElem?_eq_getElem hidx]
          simp
        rw [hget]; dsimp only [Option.getD_some]
        have hti := ht (i - 2) hidx
        cases h : pThen[i - 2]?.getD .halt with
        | halt => trivial
        | inc r next =>
          rw [h] at hti; dsimp only [shiftInstr]
          exact ⟨hti.1, by rw [ifNzProg_length]; omega⟩
        | dec r sp sz =>
          rw [h] at hti; dsimp only [shiftInstr]
          exact ⟨hti.1, by rw [ifNzProg_length]; omega, by rw [ifNzProg_length]; omega⟩
      · by_cases hJ : i = pThen.length + 2
        · subst hJ
          have hget : (ifNzProg flag pThen pElse)[pThen.length + 2]? =
              some (.dec 2 (pThen.length + pElse.length + 3) (pThen.length + pElse.length + 3)) := by
            unfold ifNzProg
            rw [List.getElem?_append_left (by simp),
              List.getElem?_append_right (by simp)]
            simp
          rw [hget]; simp [h2]
        · have hidx : i - (pThen.length + 3) < pElse.length := by omega
          have hget : (ifNzProg flag pThen pElse)[i]? =
              some (shiftInstr (pThen.length + 3) (pElse[i - (pThen.length + 3)]?.getD .halt)) := by
            unfold ifNzProg
            rw [List.getElem?_append_right (by simp; omega)]
            have hlen : ([Instr.dec flag 1 (pThen.length + 3), Instr.dec flag 1 2] ++
                shiftProg 2 pThen ++
                [Instr.dec 2 (pThen.length + pElse.length + 3) (pThen.length + pElse.length + 3)]).length =
                pThen.length + 3 := by simp
            rw [hlen, shiftProg, List.getElem?_map, List.getElem?_eq_getElem hidx]
            simp
          rw [hget]; dsimp only [Option.getD_some]
          have hei := he (i - (pThen.length + 3)) hidx
          cases h : pElse[i - (pThen.length + 3)]?.getD .halt with
          | halt => trivial
          | inc r next =>
            rw [h] at hei; dsimp only [shiftInstr]
            exact ⟨hei.1, by rw [ifNzProg_length]; omega⟩
          | dec r sp sz =>
            rw [h] at hei; dsimp only [shiftInstr]
            exact ⟨hei.1, by rw [ifNzProg_length]; omega, by rw [ifNzProg_length]; omega⟩

private theorem drain_at_one {code : Prog} {flag : ℕ}
    (h1 : code[1]? = some (.dec flag 1 2))
    (n : ℕ) (regs : ℕ → ℕ) (hr : regs flag = n) :
    (codeStep code)^[n + 1] (1, regs) = (2, upd regs flag 0) ∧
    ∀ j < n + 1, ((codeStep code)^[j] (1, regs)).1 = 1 := by
  induction n generalizing regs with
  | zero =>
    refine ⟨?_, fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; rfl⟩
    simp only [Nat.zero_add, Function.iterate_one, codeStep, h1, Option.getD_some, hr, ↓reduceIte]
    exact congrArg (2, ·) (by rw [← hr, upd_id])
  | succ n ih =>
    have hstep : codeStep code (1, regs) = (1, upd regs flag n) := by
      simp [codeStep, h1, hr]
    obtain ⟨hk, hlt⟩ := ih (upd regs flag n) (by simp)
    rw [upd_upd_same] at hk
    refine ⟨?_, ?_⟩
    · rw [show n + 1 + 1 = (n + 1) + 1 by omega, Function.iterate_succ_apply, hstep, hk]
    · intro j hj
      cases j with
      | zero => rfl
      | succ j => rw [Function.iterate_succ_apply, hstep]; exact hlt j (by omega)

theorem runsTo_ifNzProg_zero {flag : ℕ} {pThen pElse : Prog} {regs regs' : ℕ → ℕ}
    (h0 : regs flag = 0) (he : RunsTo pElse regs regs') :
    RunsTo (ifNzProg flag pThen pElse) regs regs' := by
  set code := ifNzProg flag pThen pElse
  have hs0 : codeStep code (0, regs) = (pThen.length + 3, regs) := by
    simp [code, ifNzProg, codeStep, h0]
  have hsubE : ∀ i < pElse.length, code[pThen.length + 3 + i]? =
      some (shiftInstr (pThen.length + 3) (pElse[i]?.getD .halt)) := by
    intro i hi
    have hlen : ([Instr.dec flag 1 (pThen.length + 3), Instr.dec flag 1 2] ++
        shiftProg 2 pThen ++
        [Instr.dec 2 (pThen.length + pElse.length + 3) (pThen.length + pElse.length + 3)]).length =
        pThen.length + 3 := by simp
    dsimp only [code, ifNzProg]
    rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
      shiftProg, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp
  obtain ⟨k, hk, hlt⟩ := he
  have heE := exec_embed (code := code) (p := pElse) (off := pThen.length + 3) hsubE hlt
  simp only [Nat.add_zero] at heE
  rw [hk] at heE
  refine ⟨k + 1, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hs0, heE, ifNzProg_length]; ring_nf
  · intro j hj
    cases j with
    | zero => change 0 < (ifNzProg flag pThen pElse).length; rw [ifNzProg_length]; omega
    | succ j =>
      rw [Function.iterate_succ_apply, hs0]
      have hltJ : ∀ t < j, ((codeStep pElse)^[t] (0, regs)).1 < pElse.length :=
        fun t ht => hlt t (Nat.lt_trans ht (by omega))
      have heJ := exec_embed (code := code) (p := pElse) (off := pThen.length + 3) hsubE hltJ
      simp only [Nat.add_zero] at heJ
      rw [heJ, ifNzProg_length]
      have := hlt j (by omega); omega

theorem runsTo_ifNzProg_pos {flag : ℕ} {pThen pElse : Prog} {regs regs' : ℕ → ℕ}
    (hpos : 0 < regs flag) (ht : RunsTo pThen (upd regs flag 0) regs') (hz : regs' 2 = 0) :
    RunsTo (ifNzProg flag pThen pElse) regs regs' := by
  set code := ifNzProg flag pThen pElse
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hs0 : codeStep code (0, regs) = (1, upd regs flag m) := by
    simp [code, ifNzProg, codeStep, hm]
  have h1 : code[1]? = some (.dec flag 1 2) := by simp [code, ifNzProg]
  obtain ⟨hdrain, hdrainPc⟩ := drain_at_one h1 m (upd regs flag m) (by simp)
  rw [upd_upd_same] at hdrain
  have hsubT : ∀ i < pThen.length, code[2 + i]? =
      some (shiftInstr 2 (pThen[i]?.getD .halt)) := by
    intro i hi
    dsimp only [code, ifNzProg]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
      show ([Instr.dec flag 1 (pThen.length + 3), Instr.dec flag 1 2] : Prog).length = 2 from rfl,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega),
      shiftProg, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp
  have hjmp : code[2 + pThen.length]? =
      some (.dec 2 (pThen.length + pElse.length + 3) (pThen.length + pElse.length + 3)) := by
    dsimp only [code, ifNzProg]
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    have hsub0 : 2 + pThen.length - ([Instr.dec flag 1 (pThen.length + 3), Instr.dec flag 1 2] ++
        shiftProg 2 pThen).length = 0 := by simp; omega
    rw [hsub0]; rfl
  obtain ⟨k, hk, hlt⟩ := ht
  have heT := exec_embed (code := code) (p := pThen) (off := 2) hsubT hlt
  simp only [Nat.add_zero] at heT
  rw [hk] at heT
  have hStepJmp : codeStep code (2 + pThen.length, regs') =
      (pThen.length + pElse.length + 3, regs') := by
    unfold codeStep; rw [hjmp]; simp [hz]
  refine ⟨1 + (m + 1) + k + 1, ?_, ?_⟩
  · have hEq : (codeStep code)^[1 + (m + 1) + k + 1] (0, regs) =
        codeStep code ((codeStep code)^[k] ((codeStep code)^[m + 1] (codeStep code (0, regs)))) := by
      rw [Function.iterate_succ_apply', show 1 + (m + 1) + k = k + ((m + 1) + 1) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    rw [hEq, hs0, hdrain, heT, hStepJmp, ifNzProg_length]
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0; change 0 < (ifNzProg flag pThen pElse).length; rw [ifNzProg_length]; omega
    · by_cases hj1 : j < 1 + (m + 1)
      · have hsplit : j = (j - 1) + 1 := by omega
        rw [hsplit, Function.iterate_add_apply, Function.iterate_one, hs0,
          hdrainPc (j - 1) (by omega), ifNzProg_length]
        omega
      · by_cases hj2 : j < 1 + (m + 1) + k
        · have hjT : j - (1 + (m + 1)) < k := by omega
          have hltJ : ∀ t < j - (1 + (m + 1)), ((codeStep pThen)^[t] (0, upd regs flag 0)).1 < pThen.length :=
            fun t ht => hlt t (Nat.lt_trans ht hjT)
          have heJ := exec_embed (code := code) (p := pThen) (off := 2) hsubT hltJ
          simp only [Nat.add_zero] at heJ
          have hsplit : j = (j - (1 + (m + 1))) + ((m + 1) + 1) := by omega
          rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_one, hs0, hdrain, heJ, ifNzProg_length]
          have := hlt (j - (1 + (m + 1))) hjT; omega
        · have hjEq : j = k + ((m + 1) + 1) := by omega
          rw [hjEq, Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_one, hs0, hdrain, heT, ifNzProg_length]
          omega

def repeatProg (cnt : ℕ) (body : Prog) : Prog :=
  [.dec cnt 1 (body.length + 2)] ++ shiftProg 1 body ++ [.dec 2 0 0]

@[simp] theorem repeatProg_length (cnt : ℕ) (body : Prog) :
    (repeatProg cnt body).length = body.length + 2 := by
  simp [repeatProg]

theorem subWF_repeatProg {nRegs cnt : ℕ} {body : Prog}
    (h2 : 2 < nRegs) (hc : cnt < nRegs) (hb : SubWF nRegs body) :
    SubWF nRegs (repeatProg cnt body) := by
  intro i hi
  rw [repeatProg_length] at hi
  by_cases h0 : i = 0
  · subst h0; simp [repeatProg, hc]
  · by_cases hB : i < body.length + 1
    · have hidx : i - 1 < body.length := by omega
      have hget : (repeatProg cnt body)[i]? =
          some (shiftInstr 1 (body[i - 1]?.getD .halt)) := by
        unfold repeatProg
        rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by simp; omega)]
        simp only [List.length_singleton, shiftProg, List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
      rw [hget]; dsimp only [Option.getD_some]
      have hbi := hb (i - 1) hidx
      cases h : body[i - 1]?.getD .halt with
      | halt => trivial
      | inc r next =>
        rw [h] at hbi; dsimp only [shiftInstr]
        exact ⟨hbi.1, by rw [repeatProg_length]; omega⟩
      | dec r sp sz =>
        rw [h] at hbi; dsimp only [shiftInstr]
        exact ⟨hbi.1, by rw [repeatProg_length]; omega, by rw [repeatProg_length]; omega⟩
    · have hiEq : i = body.length + 1 := by omega
      subst hiEq
      have hget : (repeatProg cnt body)[body.length + 1]? = some (.dec 2 0 0) := by
        unfold repeatProg
        rw [List.getElem?_append_right (by simp)]
        have hsub0 : body.length + 1 - ([Instr.dec cnt 1 (body.length + 2)] ++ shiftProg 1 body).length = 0 := by
          simp
        rw [hsub0]; rfl
      rw [hget]; simp [h2]

theorem runsTo_repeatProg {cnt : ℕ} {body : Prog}
    (stepFn : (ℕ → ℕ) → (ℕ → ℕ))
    (Inv : (ℕ → ℕ) → Prop)
    (hstep : ∀ r, Inv r →
      r 2 = 0 ∧
      RunsTo body r (stepFn r) ∧
      (stepFn r) cnt = r cnt ∧
      (stepFn r) 2 = 0 ∧
      Inv (stepFn r))
    (n : ℕ) (regs : ℕ → ℕ) (hcnt : regs cnt = n) (hinv : Inv (upd regs cnt 0))
    (hinvStep : ∀ m r, r cnt = m → Inv (upd r cnt 0) → Inv r)
    (hstepUpd : ∀ m r, stepFn (upd r cnt m) = upd (stepFn r) cnt m) :
    RunsTo (repeatProg cnt body) regs (stepFn^[n] (upd regs cnt 0)) := by
  set code := repeatProg cnt body
  have hsubB : ∀ i < body.length, code[1 + i]? = some (shiftInstr 1 (body[i]?.getD .halt)) := by
    intro i hi
    dsimp only [code, repeatProg]
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp),
      List.length_singleton, Nat.add_sub_cancel_left,
      shiftProg, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp
  have hjmp : code[1 + body.length]? = some (.dec 2 0 0) := by
    dsimp only [code, repeatProg]
    rw [List.getElem?_append_right (by simp)]
    have hsub0 : 1 + body.length - ([Instr.dec cnt 1 (body.length + 2)] ++ shiftProg 1 body).length = 0 := by
      simp only [List.length_append, List.length_singleton, shiftProg_length]; omega
    rw [hsub0]; rfl
  induction n generalizing regs with
  | zero =>
    refine ⟨1, ?_, fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; change 0 < (repeatProg cnt body).length; rw [repeatProg_length]; omega⟩
    simp only [Function.iterate_one, Function.iterate_zero_apply, code, repeatProg, codeStep,
      List.cons_append, List.getElem?_cons_zero, Option.getD_some, hcnt, ↓reduceIte,
      List.length_append, List.length_cons, List.length_nil, shiftProg_length]
    refine Prod.ext (by omega) ?_
    rw [← hcnt, upd_id]
  | succ n ih =>
    have hs0 : codeStep code (0, regs) = (1, upd regs cnt n) := by
      simp [code, repeatProg, codeStep, hcnt]
    have hinv1 : Inv (upd regs cnt n) := hinvStep n (upd regs cnt n) (by simp) (by simpa [upd_upd_same] using hinv)
    obtain ⟨_, hbody, hkeepCnt, hz2, hinvAfter⟩ := hstep (upd regs cnt n) hinv1
    obtain ⟨kb, hkb, hltb⟩ := hbody
    have heB := exec_embed (code := code) (p := body) (off := 1) hsubB hltb
    simp only [Nat.add_zero] at heB
    rw [hkb] at heB
    have hback : codeStep code (1 + body.length, stepFn (upd regs cnt n)) =
        (0, stepFn (upd regs cnt n)) := by
      unfold codeStep; rw [hjmp]; simp [hz2]
    have hcntAfter : (stepFn (upd regs cnt n)) cnt = n := by rw [hkeepCnt]; simp
    have hupdAfter : upd (stepFn (upd regs cnt n)) cnt 0 = stepFn (upd regs cnt 0) := by
      rw [hstepUpd n regs, upd_upd_same, ← hstepUpd 0 regs]
    have hinv0After : Inv (upd (stepFn (upd regs cnt n)) cnt 0) := by
      rw [hupdAfter]
      exact (hstep (upd regs cnt 0) hinv).2.2.2.2
    obtain ⟨kr, hkr, hltr⟩ := ih (stepFn (upd regs cnt n)) hcntAfter hinv0After
    rw [hupdAfter] at hkr
    refine ⟨(1 + kb + 1) + kr, ?_, ?_⟩
    · rw [Nat.add_comm, Function.iterate_add_apply,
        show 1 + kb + 1 = 1 + (kb + 1) by omega,
        Function.iterate_add_apply, Function.iterate_one,
        Function.iterate_add_apply, Function.iterate_one,
        hs0, heB, hback, hkr, Function.iterate_succ_apply]
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0; change 0 < (repeatProg cnt body).length; rw [repeatProg_length]; omega
      · by_cases hjB : j < 1 + kb
        · have hj' : j - 1 < kb := by omega
          have hltJ : ∀ t < j - 1, ((codeStep body)^[t] (0, upd regs cnt n)).1 < body.length :=
            fun t ht => hltb t (Nat.lt_trans ht hj')
          have heJ := exec_embed (code := code) (p := body) (off := 1) hsubB hltJ
          simp only [Nat.add_zero] at heJ
          have hsplit : j = (j - 1) + 1 := by omega
          rw [hsplit, Function.iterate_add_apply, Function.iterate_one, hs0, heJ, repeatProg_length]
          have := hltb (j - 1) hj'; omega
        · by_cases hjJmp : j = 1 + kb
          · subst hjJmp
            rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, hs0, heB, repeatProg_length]
            omega
          · have hjR : j - (1 + kb + 1) < kr := by omega
            have hsplit : j = (j - (1 + kb + 1)) + (1 + (kb + 1)) := by omega
            rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
              Function.iterate_add_apply, Function.iterate_one, hs0, heB, hback]
            exact hltr (j - (1 + kb + 1)) hjR

/-! ### 4. Arithmetic macros: `mulAddProg`, `ltTestProg`, `unpairNext`, `pairRegsProg` -/

/-- Adds `regs a * regs b` to `out`, drains `a` to `0`, preserves `b`, uses zero scratch `tmp`. -/
def mulAddProg (a b out tmp : ℕ) : Prog :=
  repeatProg a (copyAddProg b out tmp)

theorem subWF_mulAddProg {nRegs a b out tmp : ℕ}
    (h2 : 2 < nRegs) (ha : a < nRegs) (hb : b < nRegs) (ho : out < nRegs) (ht : tmp < nRegs) :
    SubWF nRegs (mulAddProg a b out tmp) :=
  subWF_repeatProg h2 ha (subWF_copyAddProg hb ho ht)

theorem runsTo_mulAddProg {a b out tmp : ℕ}
    (ha2 : a ≠ 2) (_hb2 : b ≠ 2) (ho2 : out ≠ 2) (_ht2 : tmp ≠ 2)
    (hab : a ≠ b) (hao : a ≠ out) (hat : a ≠ tmp)
    (hbo : b ≠ out) (hbt : b ≠ tmp) (hot : out ≠ tmp)
    {regs : ℕ → ℕ} (hz : regs 2 = 0) (ht0 : regs tmp = 0) :
    RunsTo (mulAddProg a b out tmp) regs
      (upd (upd regs a 0) out (regs out + regs a * regs b)) := by
  let stepFn : (ℕ → ℕ) → (ℕ → ℕ) := fun r => upd r out (r out + r b)
  let Inv : (ℕ → ℕ) → Prop := fun r => r 2 = 0 ∧ r tmp = 0
  have hrun := runsTo_repeatProg (cnt := a) (body := copyAddProg b out tmp)
    stepFn Inv
    (fun r hr => by
      refine ⟨hr.1, runsTo_copyAddProg hbo hbt hot hr.2, by simp [stepFn, hao],
        by simp [stepFn, ho2.symm, hr.1], by simp [Inv, stepFn, ho2.symm, hot.symm, hr.1, hr.2]⟩)
    (regs a) regs rfl
    ⟨by simp [ha2.symm, hz], by simp [hat.symm, ht0]⟩
    (fun m r _ h => ⟨by simpa [ha2.symm] using h.1, by simpa [hat.symm] using h.2⟩)
    (fun m r => by
      funext x
      by_cases hxa : x = a
      · subst hxa; simp [stepFn, hao]
      · by_cases hxo : x = out
        · subst hxo; simp [stepFn, hab.symm, hao.symm]
        · simp [stepFn, hxa, hxo])
  refine runsTo_congr hrun ?_
  have hiter : ∀ k (r : ℕ → ℕ), stepFn^[k] r = upd r out (r out + k * r b) := by
    intro k
    induction k with
    | zero => intro r; simp [upd_id]
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply', ih r]
      funext x
      by_cases hxo : x = out
      · subst hxo; simp [stepFn, hbo, Nat.succ_mul, Nat.add_assoc]
      · simp [stepFn, hxo]
  rw [hiter (regs a) (upd regs a 0)]
  simp [hao.symm, hab.symm]

/-- 9-instruction `<` test: sets `res := if a < b then 1 else 0` (assuming `res = ta = tb = 0`),
preserving `a` and `b` and restoring `ta = tb = 0`. -/
def ltTestProg (a b res ta tb : ℕ) : Prog :=
  [.dec b 1 5, .inc tb 2, .dec a 3 4, .inc ta 0, .inc res 5,
   .dec ta 6 7, .inc a 5, .dec tb 8 9, .inc b 7]

theorem subWF_ltTestProg {nRegs a b res ta tb : ℕ}
    (ha : a < nRegs) (hb : b < nRegs) (hr : res < nRegs) (hta : ta < nRegs) (htb : tb < nRegs) :
    SubWF nRegs (ltTestProg a b res ta tb) := by
  intro i hi
  simp [ltTestProg] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ltTestProg, ha, hb, hr, hta, htb]

private theorem ltTest_restore {a b res ta tb : ℕ}
    (hab : a ≠ b) (hata : a ≠ ta) (hatb : a ≠ tb)
    (hbta : b ≠ ta) (hbtb : b ≠ tb) (htatb : ta ≠ tb) :
    let code := ltTestProg a b res ta tb
    ∀ (r : ℕ → ℕ),
      (∃ k, (codeStep code)^[k] (5, r) =
          (9, upd (upd (upd (upd r ta 0) a (r a + r ta)) tb 0) b (r b + r tb)) ∧
        ∀ j < k, ((codeStep code)^[j] (5, r)).1 < 9) := by
  intro code r
  have hsub1 : ∀ i < (moveAddProg ta a).length,
      code[5 + i]? = some (shiftInstr 5 ((moveAddProg ta a)[i]?.getD .halt)) := by
    intro i hi; simp [moveAddProg] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  have hsub2 : ∀ i < (moveAddProg tb b).length,
      code[7 + i]? = some (shiftInstr 7 ((moveAddProg tb b)[i]?.getD .halt)) := by
    intro i hi; simp [moveAddProg] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  obtain ⟨k1, hk1, hlt1⟩ := runsTo_moveAddProg hata.symm r
  let r1 := upd (upd r ta 0) a (r a + r ta)
  obtain ⟨k2, hk2, hlt2⟩ := runsTo_moveAddProg hbtb.symm r1
  have he1 := exec_embed (code := code) (p := moveAddProg ta a) (off := 5) hsub1 hlt1
  simp only [Nat.add_zero] at he1; rw [hk1] at he1
  have he2 := exec_embed (code := code) (p := moveAddProg tb b) (off := 7) hsub2 hlt2
  simp only [Nat.add_zero] at he2; rw [hk2] at he2
  have hlen1 : (moveAddProg ta a).length = 2 := rfl
  have hlen2 : (moveAddProg tb b).length = 2 := rfl
  rw [show 5 + (moveAddProg ta a).length = 7 from rfl] at he1
  rw [show 7 + (moveAddProg tb b).length = 9 from rfl] at he2
  refine ⟨k1 + k2, ?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, he1, he2]
    dsimp only
    have hr1b : r1 b = r b := by simp [r1, upd, hab.symm, hbta]
    have hr1tb : r1 tb = r tb := by simp [r1, upd, hatb.symm, htatb.symm]
    rw [hr1b, hr1tb]
  · intro j hj
    by_cases hj1 : j < k1
    · have hltJ : ∀ t < j, ((codeStep (moveAddProg ta a))^[t] (0, r)).1 < 2 :=
        fun t ht => hlt1 t (Nat.lt_trans ht hj1)
      have heJ := exec_embed (code := code) (p := moveAddProg ta a) (off := 5) hsub1 hltJ
      simp only [Nat.add_zero] at heJ; rw [heJ]
      have h1 := hlt1 j hj1; rw [hlen1] at h1; omega
    · have hj2 : j - k1 < k2 := by omega
      have hltJ : ∀ t < j - k1, ((codeStep (moveAddProg tb b))^[t] (0, r1)).1 < 2 :=
        fun t ht => hlt2 t (Nat.lt_trans ht hj2)
      have heJ := exec_embed (code := code) (p := moveAddProg tb b) (off := 7) hsub2 hltJ
      simp only [Nat.add_zero] at heJ
      have hsplit : j = (j - k1) + k1 := by omega
      rw [hsplit, Function.iterate_add_apply, he1, heJ]
      have h2 := hlt2 (j - k1) hj2; rw [hlen2] at h2; omega

theorem runsTo_ltTestProg {a b res ta tb : ℕ}
    (hab : a ≠ b) (har : a ≠ res) (hata : a ≠ ta) (hatb : a ≠ tb)
    (hbr : b ≠ res) (hbta : b ≠ ta) (hbtb : b ≠ tb)
    (hrta : res ≠ ta) (hrtb : res ≠ tb) (htatb : ta ≠ tb)
    {regs : ℕ → ℕ} (hr0 : regs res = 0) (hta0 : regs ta = 0) (htb0 : regs tb = 0) :
    RunsTo (ltTestProg a b res ta tb) regs
      (upd regs res (if regs a < regs b then 1 else 0)) := by
  set code := ltTestProg a b res ta tb
  suffices ∀ nb (r : ℕ → ℕ), r b = nb → r res = 0 →
      ∃ k, (codeStep code)^[k] (0, r) =
          (9, upd (upd (upd (upd (upd r res (if r a < r b then 1 else 0)) ta 0)
              a (r a + r ta)) tb 0) b (r b + r tb)) ∧
        ∀ j < k, ((codeStep code)^[j] (0, r)).1 < 9 by
    obtain ⟨k, hk, hlt⟩ := this (regs b) regs rfl hr0
    refine ⟨k, ?_, hlt⟩
    rw [hk]
    refine Prod.ext rfl ?_
    funext x
    by_cases hxb : x = b
    · subst hxb; simp [upd, htb0, hbr]
    · by_cases hxtb : x = tb
      · subst hxtb; simp [upd, htb0, hrtb.symm, hxb]
      · by_cases hxa : x = a
        · subst hxa; simp [upd, hta0, har, hxb, hxtb]
        · by_cases hxta : x = ta
          · subst hxta; simp [upd, hta0, hrta.symm, hxb, hxtb, hxa]
          · simp [upd, hxb, hxtb, hxa, hxta]
  intro nb
  induction nb with
  | zero =>
    intro r hrb hrr
    have hs0 : codeStep code (0, r) = (5, r) := by simp [code, ltTestProg, codeStep, hrb]
    obtain ⟨kr, hkr, hltr⟩ := ltTest_restore (res := res) hab hata hatb hbta hbtb htatb r
    refine ⟨kr + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hs0, hkr]
      refine Prod.ext rfl ?_
      have hnotlt : ¬ r a < r b := by omega
      simp only [hnotlt, ↓reduceIte]
      rw [← hrr, upd_id]
    · intro j hj
      cases j with
      | zero => simp only [Function.iterate_zero, id_eq]; omega
      | succ j => rw [Function.iterate_succ_apply, hs0]; exact hltr j (by omega)
  | succ nb ih =>
    intro r hrb hrr
    let r1 := upd r b nb
    let r2 := upd r1 tb (r tb + 1)
    have hs0 : codeStep code (0, r) = (1, r1) := by simp [code, ltTestProg, codeStep, hrb, r1]
    have hs1 : codeStep code (1, r1) = (2, r2) := by
      simp [code, ltTestProg, codeStep, r2, r1, hbtb.symm]
    by_cases ha0 : r a = 0
    · have ha0' : r2 a = 0 := by simp [r2, r1, ha0, hab, hatb]
      let r3 := upd r2 res 1
      have hs2 : codeStep code (2, r2) = (4, r2) := by
        simp [code, ltTestProg, codeStep, ha0']
      have hs4 : codeStep code (4, r2) = (5, r3) := by
        have hrr2 : r2 res = 0 := by simp [r2, r1, hrr, hbr.symm, hrtb]
        simp [code, ltTestProg, codeStep, r3, hrr2]
      obtain ⟨kr, hkr, hltr⟩ := ltTest_restore (res := res) hab hata hatb hbta hbtb htatb r3
      refine ⟨kr + 4, ?_, ?_⟩
      · rw [show kr + 4 = kr + 1 + 1 + 1 + 1 by omega, Function.iterate_succ_apply, hs0,
          Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2,
          Function.iterate_succ_apply, hs4, hkr]
        refine Prod.ext rfl ?_
        have hltab : r a < r b := by omega
        simp only [hltab, ↓reduceIte]
        funext x
        by_cases hxb : x = b
        · subst hxb; simp [r3, r2, r1, upd, hrb, hbr, hbtb, hrtb.symm]; omega
        · by_cases hxtb : x = tb
          · subst hxtb; simp [upd, hxb]
          · by_cases hxa : x = a
            · subst hxa; simp [r3, r2, r1, upd, hxb, hxtb, har, hrta.symm, htatb, hbta.symm]
            · by_cases hxta : x = ta
              · subst hxta; simp [r3, upd, hxb, hxtb, hxa]
              · by_cases hxr : x = res
                · subst hxr; simp [r3, r2, r1, upd, hxb, hxtb, hxa, hxta]
                · simp [r3, r2, r1, upd, hxb, hxtb, hxa, hxta, hxr]
      · intro j hj
        cases j with
        | zero => simp only [Function.iterate_zero, id_eq]; omega
        | succ j => cases j with
          | zero => simp [hs0]
          | succ j => cases j with
            | zero => rw [Function.iterate_succ_apply, hs0, Function.iterate_one, hs1]; simp
            | succ j => cases j with
              | zero => rw [Function.iterate_succ_apply, hs0, Function.iterate_succ_apply, hs1, Function.iterate_one, hs2]; simp
              | succ j =>
                rw [Function.iterate_succ_apply, hs0, Function.iterate_succ_apply, hs1,
                  Function.iterate_succ_apply, hs2, Function.iterate_succ_apply, hs4]
                exact hltr j (by omega)
    · obtain ⟨na, hna⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      have hna2 : r2 a = na + 1 := by simp [r2, r1, hna, hab, hatb]
      let r3 := upd r2 a na
      let r4 := upd r3 ta (r ta + 1)
      have hs2 : codeStep code (2, r2) = (3, r3) := by
        simp [code, ltTestProg, codeStep, hna2, r3]
      have hs3 : codeStep code (3, r3) = (0, r4) := by
        have hta3 : r3 ta = r ta := by simp [r3, r2, r1, hata.symm, htatb, hbta.symm]
        simp [code, ltTestProg, codeStep, r4, hta3]
      have hrb4 : r4 b = nb := by simp [r4, r3, r2, r1, hbta, hab.symm, hbtb]
      have hrr4 : r4 res = 0 := by simp [r4, r3, r2, r1, hrta, har.symm, hrtb, hbr.symm, hrr]
      obtain ⟨kr, hkr, hltr⟩ := ih r4 hrb4 hrr4
      refine ⟨kr + 4, ?_, ?_⟩
      · rw [show kr + 4 = kr + 1 + 1 + 1 + 1 by omega, Function.iterate_succ_apply, hs0,
          Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2,
          Function.iterate_succ_apply, hs3, hkr]
        refine Prod.ext rfl ?_
        have hltEq : (r4 a < r4 b) ↔ (r a < r b) := by
          have hra4 : r4 a = na := by simp [r4, r3, hata]
          rw [hra4, hrb4, hna, hrb]; omega
        funext x
        by_cases hxb : x = b
        · subst hxb; simp [r4, r3, r2, r1, upd, hrb, hrb4, htatb.symm, hatb.symm]; omega
        · by_cases hxtb : x = tb
          · subst hxtb; simp [upd, hxb]
          · by_cases hxa : x = a
            · subst hxa; simp [r4, r3, r2, r1, upd, hna, hxb, hxtb, hata]; omega
            · by_cases hxta : x = ta
              · subst hxta; simp [upd, hxb, hxtb, hxa]
              · by_cases hxr : x = res
                · subst hxr; simp only [upd, hxb, hxtb, hxa, hxta, ↓reduceIte, hltEq]
                · simp [r4, r3, r2, r1, upd, hxb, hxtb, hxa, hxta, hxr]
      · intro j hj
        cases j with
        | zero => simp only [Function.iterate_zero, id_eq]; omega
        | succ j => cases j with
          | zero => simp [hs0]
          | succ j => cases j with
            | zero => rw [Function.iterate_succ_apply, hs0, Function.iterate_one, hs1]; simp
            | succ j => cases j with
              | zero => rw [Function.iterate_succ_apply, hs0, Function.iterate_succ_apply, hs1, Function.iterate_one, hs2]; simp
              | succ j =>
                rw [Function.iterate_succ_apply, hs0, Function.iterate_succ_apply, hs1,
                  Function.iterate_succ_apply, hs2, Function.iterate_succ_apply, hs3]
                exact hltr j (by omega)

/-- Exact inverse stepper for `Nat.pair`: `unpairNext^[n] (0, 0) = Nat.unpair n`. -/
def unpairNext (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < p.2 then
    if p.1 + 1 < p.2 then (p.1 + 1, p.2) else (p.1 + 1, 0)
  else
    if p.2 < p.1 then (p.1, p.2 + 1) else (0, p.2 + 1)

theorem pair_unpairNext (p : ℕ × ℕ) :
    Nat.pair (unpairNext p).1 (unpairNext p).2 = Nat.pair p.1 p.2 + 1 := by
  unfold unpairNext Nat.pair
  by_cases h1 : p.1 < p.2
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : p.1 + 1 < p.2
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2]
      have heq : p.1 + 1 = p.2 := by omega
      have hnot : ¬ p.1 + 1 < 0 := by omega
      rw [if_neg hnot, ← heq]; ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : p.2 < p.1
    · rw [if_pos h2]
      have hnot : ¬ p.1 < p.2 + 1 := by omega
      rw [if_neg hnot]; ring
    · rw [if_neg h2]
      have heq : p.2 = p.1 := by omega
      have hpos : 0 < p.2 + 1 := by omega
      rw [if_pos hpos, heq]; ring

theorem iterate_unpairNext (n : ℕ) :
    unpairNext^[n] (0, 0) = Nat.unpair n := by
  have hp : ∀ k, Nat.pair (unpairNext^[k] (0, 0)).1 (unpairNext^[k] (0, 0)).2 = k := by
    intro k
    induction k with
    | zero => simp [Nat.pair]
    | succ k ih =>
      rw [Function.iterate_succ_apply', pair_unpairNext, ih]
  have h := congrArg Nat.unpair (hp n)
  rwa [Nat.unpair_pair] at h

/-- One step of `unpairNext` on registers `(u, v)` using zero scratch `(flag, ta, tb)`. -/
def unpairStepProg (u v flag ta tb : ℕ) : Prog :=
  seq (ltTestProg u v flag ta tb)
    (ifNzProg flag
      (seq (incProg u) (seq (ltTestProg u v flag ta tb) (ifNzProg flag [] (clearProg v))))
      (seq (ltTestProg v u flag ta tb) (ifNzProg flag (incProg v) (seq (clearProg u) (incProg v)))))

theorem subWF_unpairStepProg {nRegs u v flag ta tb : ℕ}
    (h2 : 2 < nRegs) (hu : u < nRegs) (hv : v < nRegs)
    (hf : flag < nRegs) (hta : ta < nRegs) (htb : tb < nRegs) :
    SubWF nRegs (unpairStepProg u v flag ta tb) :=
  subWF_seq (subWF_ltTestProg hu hv hf hta htb)
    (subWF_ifNzProg h2 hf
      (subWF_seq (subWF_incProg hu)
        (subWF_seq (subWF_ltTestProg hu hv hf hta htb)
          (subWF_ifNzProg h2 hf (subWF_nil nRegs) (subWF_clearProg hv))))
      (subWF_seq (subWF_ltTestProg hv hu hf hta htb)
        (subWF_ifNzProg h2 hf (subWF_incProg hv) (subWF_seq (subWF_clearProg hu) (subWF_incProg hv)))))

theorem runsTo_unpairStepProg {u v flag ta tb : ℕ}
    (hu2 : u ≠ 2) (hv2 : v ≠ 2) (hf2 : flag ≠ 2)
    (huv : u ≠ v) (huf : u ≠ flag) (huta : u ≠ ta) (hutb : u ≠ tb)
    (hvf : v ≠ flag) (hvta : v ≠ ta) (hvtb : v ≠ tb)
    (hfta : flag ≠ ta) (hftb : flag ≠ tb) (htatb : ta ≠ tb)
    {regs : ℕ → ℕ} (hz : regs 2 = 0) (hf0 : regs flag = 0) (hta0 : regs ta = 0) (htb0 : regs tb = 0) :
    RunsTo (unpairStepProg u v flag ta tb) regs
      (upd (upd regs u (unpairNext (regs u, regs v)).1) v (unpairNext (regs u, regs v)).2) := by
  have hlt1 := runsTo_ltTestProg huv huf huta hutb hvf hvta hvtb hfta hftb htatb hf0 hta0 htb0
  refine runsTo_seq hlt1 ?_
  by_cases h1 : regs u < regs v
  · simp only [h1, ↓reduceIte]
    refine runsTo_ifNzProg_pos (by simp) ?_ (by simp [hu2.symm, hv2.symm, hz])
    rw [upd_upd_same, ← hf0, upd_id]
    have hinc := runsTo_incProg u regs
    let r1 := upd regs u (regs u + 1)
    have hlt2 := runsTo_ltTestProg huv huf huta hutb hvf hvta hvtb hfta hftb htatb
      (regs := r1) (by simp [r1, huf.symm, hf0]) (by simp [r1, huta.symm, hta0]) (by simp [r1, hutb.symm, htb0])
    refine runsTo_seq hinc (runsTo_seq hlt2 ?_)
    have hr1u : r1 u = regs u + 1 := by simp [r1]
    have hr1v : r1 v = regs v := by simp [r1, huv.symm]
    rw [hr1u, hr1v]
    by_cases h2 : regs u + 1 < regs v
    · simp only [h2, ↓reduceIte]
      refine runsTo_ifNzProg_pos (by simp) ?_ (by simp [hu2.symm, hv2.symm, hz])
      rw [upd_upd_same]
      refine runsTo_congr (runsTo_nil _) ?_
      funext x
      by_cases hxf : x = flag
      · subst hxf; simp [r1, upd, huf.symm, hvf.symm, hf0]
      · by_cases hxv : x = v
        · subst hxv; simp [r1, upd, unpairNext, h1, h2, hxf, huv.symm]
        · by_cases hxu : x = u
          · subst hxu; simp [r1, upd, unpairNext, h1, h2, hxf, hxv]
          · simp [r1, upd, hxf, hxv, hxu]
    · simp only [h2, ↓reduceIte]
      refine runsTo_ifNzProg_zero (by simp) ?_
      refine runsTo_congr (runsTo_clearProg v _) ?_
      funext x
      by_cases hxv : x = v
      · subst hxv; simp [upd, unpairNext, h1, h2]
      · by_cases hxf : x = flag
        · subst hxf; simp [upd, hxv, huf.symm, hf0]
        · by_cases hxu : x = u
          · subst hxu; simp [r1, upd, unpairNext, h1, h2, hxv, hxf]
          · simp [r1, upd, hxv, hxf, hxu]
  · simp only [h1, ↓reduceIte]
    refine runsTo_ifNzProg_zero (by simp) ?_
    rw [← hf0, upd_id]
    have hlt2 := runsTo_ltTestProg huv.symm hvf hvta hvtb huf huta hutb hfta hftb htatb hf0 hta0 htb0
    refine runsTo_seq hlt2 ?_
    by_cases h2 : regs v < regs u
    · simp only [h2, ↓reduceIte]
      refine runsTo_ifNzProg_pos (by simp) ?_ (by simp [hu2.symm, hv2.symm, hz])
      rw [upd_upd_same, ← hf0, upd_id]
      refine runsTo_congr (runsTo_incProg v regs) ?_
      funext x
      by_cases hxv : x = v
      · subst hxv; simp [unpairNext, h1, h2]
      · by_cases hxu : x = u
        · subst hxu; simp [unpairNext, h1, h2, huv]
        · simp [hxv, hxu]
    · simp only [h2, ↓reduceIte]
      refine runsTo_ifNzProg_zero (by simp) ?_
      rw [← hf0, upd_id]
      refine runsTo_congr (runsTo_seq (runsTo_clearProg u regs) (runsTo_incProg v _)) ?_
      funext x
      by_cases hxv : x = v
      · subst hxv; simp [upd, unpairNext, h1, h2, huv.symm]
      · by_cases hxu : x = u
        · subst hxu; simp [upd, unpairNext, h1, h2, hxv]
        · simp [upd, hxv, hxu]

/-- Computes `(u, v) := Nat.unpair (regs src)` (assuming `u = v = cnt = flag = ta = tb = 0`),
preserving `src` and restoring `cnt = flag = ta = tb = 0`. -/
def unpairRegsProg (src u v cnt flag ta tb : ℕ) : Prog :=
  seq (copyAddProg src cnt flag) (repeatProg cnt (unpairStepProg u v flag ta tb))

theorem subWF_unpairRegsProg {nRegs src u v cnt flag ta tb : ℕ}
    (h2 : 2 < nRegs) (hs : src < nRegs) (hu : u < nRegs) (hv : v < nRegs)
    (hc : cnt < nRegs) (hf : flag < nRegs) (hta : ta < nRegs) (htb : tb < nRegs) :
    SubWF nRegs (unpairRegsProg src u v cnt flag ta tb) :=
  subWF_seq (subWF_copyAddProg hs hc hf) (subWF_repeatProg h2 hc (subWF_unpairStepProg h2 hu hv hf hta htb))

theorem runsTo_unpairRegsProg {src u v cnt flag ta tb : ℕ}
    (hu2 : u ≠ 2) (hv2 : v ≠ 2) (hc2 : cnt ≠ 2) (hf2 : flag ≠ 2)
    (hsu : src ≠ u) (hsv : src ≠ v) (hsc : src ≠ cnt) (hsf : src ≠ flag)
    (huv : u ≠ v) (huc : u ≠ cnt) (huf : u ≠ flag) (huta : u ≠ ta) (hutb : u ≠ tb)
    (hvc : v ≠ cnt) (hvf : v ≠ flag) (hvta : v ≠ ta) (hvtb : v ≠ tb)
    (hcf : cnt ≠ flag) (hcta : cnt ≠ ta) (hctb : cnt ≠ tb)
    (hfta : flag ≠ ta) (hftb : flag ≠ tb) (htatb : ta ≠ tb)
    {regs : ℕ → ℕ} (hz : regs 2 = 0)
    (hu0 : regs u = 0) (hv0 : regs v = 0) (hc0 : regs cnt = 0)
    (hf0 : regs flag = 0) (hta0 : regs ta = 0) (htb0 : regs tb = 0) :
    RunsTo (unpairRegsProg src u v cnt flag ta tb) regs
      (upd (upd regs u (Nat.unpair (regs src)).1) v (Nat.unpair (regs src)).2) := by
  have hcopy := runsTo_copyAddProg hsc hsf hcf hf0
  let r1 := upd regs cnt (regs cnt + regs src)
  let stepFn : (ℕ → ℕ) → (ℕ → ℕ) := fun r =>
    upd (upd r u (unpairNext (r u, r v)).1) v (unpairNext (r u, r v)).2
  let Inv : (ℕ → ℕ) → Prop := fun r => r 2 = 0 ∧ r flag = 0 ∧ r ta = 0 ∧ r tb = 0
  have hrep := runsTo_repeatProg (cnt := cnt) (body := unpairStepProg u v flag ta tb)
    stepFn Inv
    (fun r hr => by
      refine ⟨hr.1,
        runsTo_unpairStepProg hu2 hv2 hf2 huv huf huta hutb hvf hvta hvtb hfta hftb htatb
          hr.1 hr.2.1 hr.2.2.1 hr.2.2.2,
        by simp [stepFn, huc.symm, hvc.symm],
        by simp [stepFn, hu2.symm, hv2.symm, hr.1],
        ⟨by simp [stepFn, hu2.symm, hv2.symm, hr.1],
         by simp [stepFn, huf.symm, hvf.symm, hr.2.1],
         by simp [stepFn, huta.symm, hvta.symm, hr.2.2.1],
         by simp [stepFn, hutb.symm, hvtb.symm, hr.2.2.2]⟩⟩)
    (regs src) r1 (by simp [r1, hc0])
    ⟨by simp [r1, hc2.symm, hz], by simp [r1, hcf.symm, hf0],
     by simp [r1, hcta.symm, hta0], by simp [r1, hctb.symm, htb0]⟩
    (fun m r _ h =>
      ⟨by simpa [hc2.symm] using h.1, by simpa [hcf.symm] using h.2.1,
       by simpa [hcta.symm] using h.2.2.1, by simpa [hctb.symm] using h.2.2.2⟩)
    (fun m r => by
      funext x
      by_cases hxc : x = cnt
      · subst hxc; simp [stepFn, upd, huc.symm, hvc.symm]
      · by_cases hxv : x = v
        · subst hxv; simp [stepFn, upd, hxc, huc]
        · by_cases hxu : x = u
          · subst hxu; simp [stepFn, upd, hxc, hxv, hvc]
          · simp [stepFn, upd, hxc, hxv, hxu])
  refine runsTo_congr (runsTo_seq hcopy hrep) ?_
  have hiter : ∀ k (r : ℕ → ℕ),
      stepFn^[k] r = upd (upd r u (unpairNext^[k] (r u, r v)).1) v (unpairNext^[k] (r u, r v)).2 := by
    intro k
    induction k with
    | zero => intro r; simp [upd_id]
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply', ih r, Function.iterate_succ_apply']
      funext x
      by_cases hxv : x = v
      · subst hxv; simp [stepFn, huv]
      · by_cases hxu : x = u
        · subst hxu; simp [stepFn, huv]
        · simp [stepFn, hxv, hxu]
  have hr10 : upd r1 cnt 0 = regs := by
    dsimp only [r1]; rw [upd_upd_same, ← hc0, upd_id]
  rw [hr10, hiter (regs src) regs, hu0, hv0, iterate_unpairNext]

/-- Computes `out := Nat.pair (regs a) (regs b)` (assuming `out = s0 = s1 = s2 = 0`),
preserving `a` and `b` and restoring `s0 = s1 = s2 = 0`. -/
def pairRegsProg (a b out s0 s1 s2 : ℕ) : Prog :=
  seq (ltTestProg a b s0 s1 s2)
    (ifNzProg s0
      (seq (copyAddProg b s1 s2) (seq (mulAddProg s1 b out s2) (copyAddProg a out s2)))
      (seq (copyAddProg a s1 s2) (seq (mulAddProg s1 a out s2)
        (seq (copyAddProg a out s2) (copyAddProg b out s2)))))

theorem subWF_pairRegsProg {nRegs a b out s0 s1 s2 : ℕ}
    (h2 : 2 < nRegs) (ha : a < nRegs) (hb : b < nRegs) (ho : out < nRegs)
    (hs0 : s0 < nRegs) (hs1 : s1 < nRegs) (hs2 : s2 < nRegs) :
    SubWF nRegs (pairRegsProg a b out s0 s1 s2) :=
  subWF_seq (subWF_ltTestProg ha hb hs0 hs1 hs2)
    (subWF_ifNzProg h2 hs0
      (subWF_seq (subWF_copyAddProg hb hs1 hs2)
        (subWF_seq (subWF_mulAddProg h2 hs1 hb ho hs2) (subWF_copyAddProg ha ho hs2)))
      (subWF_seq (subWF_copyAddProg ha hs1 hs2)
        (subWF_seq (subWF_mulAddProg h2 hs1 ha ho hs2)
          (subWF_seq (subWF_copyAddProg ha ho hs2) (subWF_copyAddProg hb ho hs2)))))

theorem runsTo_pairRegsProg {a b out s0 s1 s2 : ℕ}
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) (ho2 : out ≠ 2) (_hs02 : s0 ≠ 2) (hs12 : s1 ≠ 2) (hs22 : s2 ≠ 2)
    (hab : a ≠ b) (hao : a ≠ out) (has0 : a ≠ s0) (has1 : a ≠ s1) (has2 : a ≠ s2)
    (hbo : b ≠ out) (hbs0 : b ≠ s0) (hbs1 : b ≠ s1) (hbs2 : b ≠ s2)
    (hos0 : out ≠ s0) (hos1 : out ≠ s1) (hos2 : out ≠ s2)
    (hs01 : s0 ≠ s1) (hs02' : s0 ≠ s2) (hs12' : s1 ≠ s2)
    {regs : ℕ → ℕ} (hz : regs 2 = 0)
    (ho0 : regs out = 0) (hs00 : regs s0 = 0) (hs10 : regs s1 = 0) (hs20 : regs s2 = 0) :
    RunsTo (pairRegsProg a b out s0 s1 s2) regs
      (upd regs out (Nat.pair (regs a) (regs b))) := by
  have hlt := runsTo_ltTestProg hab has0 has1 has2 hbs0 hbs1 hbs2 hs01 hs02' hs12' hs00 hs10 hs20
  refine runsTo_seq hlt ?_
  by_cases h : regs a < regs b
  · simp only [h, ↓reduceIte]
    refine runsTo_ifNzProg_pos (by simp) ?_ (by simp [ho2.symm, hz])
    rw [upd_upd_same, ← hs00, upd_id]
    have hc1 := runsTo_copyAddProg hbs1 hbs2 hs12' hs20
    let r1 := upd regs s1 (regs s1 + regs b)
    have hm := runsTo_mulAddProg hs12 hb2 ho2 hs22 hbs1.symm hos1.symm hs12' hbo hbs2 hos2
      (regs := r1) (by simp [r1, hs12.symm, hz]) (by simp [r1, hs12'.symm, hs20])
    let r2 := upd (upd r1 s1 0) out (r1 out + r1 s1 * r1 b)
    have hc2 := runsTo_copyAddProg hao has2 hos2 (regs := r2)
      (by simp [r2, r1, hos2.symm, hs12'.symm, hs20])
    refine runsTo_congr (runsTo_seq hc1 (runsTo_seq hm hc2)) ?_
    funext x
    by_cases hxo : x = out
    · subst hxo
      simp [r2, r1, upd, Nat.pair, h, ho0, hs10, hos1, has1, hao]
    · by_cases hxs1 : x = s1
      · subst hxs1; simp [r2, r1, upd, hxo, hs10]
      · simp [r2, r1, upd, hxo, hxs1]
  · simp only [h, ↓reduceIte]
    refine runsTo_ifNzProg_zero (by simp) ?_
    rw [← hs00, upd_id]
    have hc1 := runsTo_copyAddProg has1 has2 hs12' hs20
    let r1 := upd regs s1 (regs s1 + regs a)
    have hm := runsTo_mulAddProg hs12 ha2 ho2 hs22 has1.symm hos1.symm hs12' hao has2 hos2
      (regs := r1) (by simp [r1, hs12.symm, hz]) (by simp [r1, hs12'.symm, hs20])
    let r2 := upd (upd r1 s1 0) out (r1 out + r1 s1 * r1 a)
    have hc2 := runsTo_copyAddProg hao has2 hos2 (regs := r2)
      (by simp [r2, r1, hos2.symm, hs12'.symm, hs20])
    let r3 := upd r2 out (r2 out + r2 a)
    have hc3 := runsTo_copyAddProg hbo hbs2 hos2 (regs := r3)
      (by simp [r3, r2, r1, hos2.symm, hs12'.symm, hs20])
    refine runsTo_congr (runsTo_seq hc1 (runsTo_seq hm (runsTo_seq hc2 hc3))) ?_
    funext x
    by_cases hxo : x = out
    · subst hxo
      simp [r3, r2, r1, Nat.pair, h, ho0, hs10, hos1, has1, hao, hbo, hbs1]
    · by_cases hxs1 : x = s1
      · subst hxs1; simp [r3, r2, r1, hos1.symm, hs10]
      · simp [r3, r2, r1, hxo, hxs1]

/-! ### 5. Compiling every `Nat.Primrec` function to a clean-stack subroutine -/

/-- A subroutine `p` computes `f` at register window `[base, base + width)` (with `2 < base`
and `2 ≤ width`): given input in `base`, `regs 2 = 0`, and zeros in `(base, base + width)`,
it terminates with `f (regs base)` in `base + 1`, `base` preserved, scratch restored to `0`,
and all registers outside `[base, base + width)` untouched. -/
def Computes (f : ℕ → ℕ) (base width : ℕ) (p : Prog) : Prop :=
  2 ≤ width ∧
  SubWF (base + width) p ∧
  ∀ regs : ℕ → ℕ,
    regs 2 = 0 →
    (∀ r, base < r → r < base + width → regs r = 0) →
    RunsTo p regs (upd regs (base + 1) (f (regs base)))

theorem computes_widen {f : ℕ → ℕ} {base w1 w2 : ℕ} {p : Prog}
    (hw : w1 ≤ w2) (hc : Computes f base w1 p) : Computes f base w2 p := by
  have hw1 := hc.1
  refine ⟨by omega, subWF_mono (by omega) hc.2.1, fun regs hz h0 => ?_⟩
  exact hc.2.2 regs hz (fun r h1 h2 => h0 r h1 (by omega))

theorem natPrimrec_computable {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∀ base : ℕ, 2 < base → ∃ width p, Computes f base width p := by
  induction hf with
  | zero =>
    intro base hbase
    refine ⟨2, [], le_rfl, subWF_nil _, fun regs _ h0 => ?_⟩
    refine runsTo_congr (runsTo_nil regs) ?_
    have h1 : regs (base + 1) = 0 := h0 (base + 1) (by omega) (by omega)
    rw [← h1, upd_id]
  | succ =>
    intro base hbase
    refine ⟨3, seq (copyAddProg base (base + 1) (base + 2)) (incProg (base + 1)), by omega,
      subWF_seq (subWF_copyAddProg (by omega) (by omega) (by omega)) (subWF_incProg (by omega)),
      fun regs _ h0 => ?_⟩
    have h1 : regs (base + 1) = 0 := h0 (base + 1) (by omega) (by omega)
    have h2 : regs (base + 2) = 0 := h0 (base + 2) (by omega) (by omega)
    have hc := runsTo_copyAddProg (a := base) (b := base + 1) (tmp := base + 2)
      (by omega) (by omega) (by omega) h2
    have hi := runsTo_incProg (base + 1) (upd regs (base + 1) (regs (base + 1) + regs base))
    refine runsTo_congr (runsTo_seq hc hi) ?_
    rw [upd_upd_same]; simp [h1]
  | left =>
    intro base hbase
    -- slots: base=src, base+1=u (out), base+2=v, base+3=cnt, base+4=flag, base+5=ta, base+6=tb
    let p := seq (unpairRegsProg base (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6))
      (clearProg (base + 2))
    refine ⟨7, p, by omega,
      subWF_seq (subWF_unpairRegsProg (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)) (subWF_clearProg (by omega)),
      fun regs hz h0 => ?_⟩
    have hu := runsTo_unpairRegsProg
      (src := base) (u := base + 1) (v := base + 2) (cnt := base + 3)
      (flag := base + 4) (ta := base + 5) (tb := base + 6)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hz
      (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega))
      (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega))
    have hclr := runsTo_clearProg (base + 2)
      (upd (upd regs (base + 1) (Nat.unpair (regs base)).1) (base + 2) (Nat.unpair (regs base)).2)
    refine runsTo_congr (runsTo_seq hu hclr) ?_
    rw [upd_upd_same]
    funext x
    by_cases hx2 : x = base + 2
    · subst hx2; simp [h0 (base + 2) (by omega) (by omega)]
    · simp [hx2]
  | right =>
    intro base hbase
    -- slots: base=src, base+1=out, base+2=u, base+3=cnt, base+4=flag, base+5=ta, base+6=tb
    let p := seq (unpairRegsProg base (base + 2) (base + 1) (base + 3) (base + 4) (base + 5) (base + 6))
      (clearProg (base + 2))
    refine ⟨7, p, by omega,
      subWF_seq (subWF_unpairRegsProg (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)) (subWF_clearProg (by omega)),
      fun regs hz h0 => ?_⟩
    have hu := runsTo_unpairRegsProg
      (src := base) (u := base + 2) (v := base + 1) (cnt := base + 3)
      (flag := base + 4) (ta := base + 5) (tb := base + 6)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hz
      (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega))
      (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega))
    have hclr := runsTo_clearProg (base + 2)
      (upd (upd regs (base + 2) (Nat.unpair (regs base)).1) (base + 1) (Nat.unpair (regs base)).2)
    refine runsTo_congr (runsTo_seq hu hclr) ?_
    funext x
    by_cases hx2 : x = base + 2
    · subst hx2; simp [h0 (base + 2) (by omega) (by omega)]
    · by_cases hx1 : x = base + 1
      · subst hx1; simp
      · simp [hx2, hx1]
  | @pair f g _ _ ihf ihg =>
    intro base hbase
    obtain ⟨wf, pf, hcf⟩ := ihf base hbase
    obtain ⟨wg, pg, hcg⟩ := ihg base hbase
    let W := max wf wg
    let rA := base + W
    let rB := base + W + 1
    let s0 := base + W + 2
    let s1 := base + W + 3
    let s2 := base + W + 4
    let p :=
      seq pf
        (seq (moveAddProg (base + 1) rA)
          (seq pg
            (seq (moveAddProg (base + 1) rB)
              (seq (pairRegsProg rA rB (base + 1) s0 s1 s2)
                (seq (clearProg rA) (clearProg rB))))))
    refine ⟨W + 5, p, by omega, ?_, fun regs hz h0 => ?_⟩
    · refine subWF_seq (subWF_mono (by omega) hcf.2.1)
        (subWF_seq (subWF_moveAddProg (by omega) (by omega))
          (subWF_seq (subWF_mono (by omega) hcg.2.1)
            (subWF_seq (subWF_moveAddProg (by omega) (by omega))
              (subWF_seq (subWF_pairRegsProg (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega))
                (subWF_seq (subWF_clearProg (by omega)) (subWF_clearProg (by omega)))))))
    · have hW2 : 2 ≤ W := le_trans hcf.1 (le_max_left wf wg)
      have h1 := hcf.2.2 regs hz (fun r ha hb => h0 r ha (by omega))
      let regs1 := upd regs (base + 1) (f (regs base))
      have h2 := runsTo_moveAddProg (a := base + 1) (b := rA) (by omega) regs1
      let regs2 := upd (upd regs1 (base + 1) 0) rA (regs1 rA + regs1 (base + 1))
      change RunsTo (moveAddProg (base + 1) rA) regs1 regs2 at h2
      have hregs2_eq : regs2 = upd regs rA (f (regs base)) := by
        funext x
        by_cases hxA : x = rA
        · subst hxA
          have hrA0 : regs rA = 0 := h0 rA (by omega) (by omega)
          simp [regs2, regs1, upd, hrA0, show rA ≠ base + 1 by omega]
        · by_cases hx1 : x = base + 1
          · subst hx1; simp [regs2, regs1, upd, h0 (base + 1) (by omega) (by omega), show base + 1 ≠ rA by omega]
          · simp [regs2, regs1, upd, hxA, hx1]
      rw [hregs2_eq] at h2
      let regs2' := upd regs rA (f (regs base))
      have h3 := hcg.2.2 regs2' (by simp [regs2', show (2 : ℕ) ≠ rA by omega, hz])
        (fun r ha hb => by simp [regs2', show r ≠ rA by omega, h0 r ha (by omega)])
      have hregs2'_base : regs2' base = regs base := by simp [regs2', show base ≠ rA by omega]
      rw [hregs2'_base] at h3
      let regs3 := upd regs2' (base + 1) (g (regs base))
      have h4 := runsTo_moveAddProg (a := base + 1) (b := rB) (by omega) regs3
      let regs4 := upd (upd regs3 (base + 1) 0) rB (regs3 rB + regs3 (base + 1))
      change RunsTo (moveAddProg (base + 1) rB) regs3 regs4 at h4
      have hregs4_eq : regs4 = upd (upd regs rA (f (regs base))) rB (g (regs base)) := by
        funext x
        by_cases hxB : x = rB
        · subst hxB
          have hrB0 : regs rB = 0 := h0 rB (by omega) (by omega)
          simp [regs4, regs3, regs2', upd, hrB0, show rB ≠ base + 1 by omega, show rB ≠ rA by omega]
        · by_cases hx1 : x = base + 1
          · subst hx1; simp [regs4, regs3, regs2', upd, h0 (base + 1) (by omega) (by omega),
              show base + 1 ≠ rA by omega, show base + 1 ≠ rB by omega]
          · simp [regs4, regs3, regs2', upd, hxB, hx1]
      rw [hregs4_eq] at h4
      let regs4' := upd (upd regs rA (f (regs base))) rB (g (regs base))
      have h5 := runsTo_pairRegsProg (a := rA) (b := rB) (out := base + 1) (s0 := s0) (s1 := s1) (s2 := s2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (regs := regs4')
        (by simp [regs4', show (2 : ℕ) ≠ rA by omega, show (2 : ℕ) ≠ rB by omega, hz])
        (by simp [regs4', show base + 1 ≠ rA by omega, show base + 1 ≠ rB by omega, h0 (base + 1) (by omega) (by omega)])
        (by simp [regs4', show s0 ≠ rA by omega, show s0 ≠ rB by omega, h0 s0 (by omega) (by omega)])
        (by simp [regs4', show s1 ≠ rA by omega, show s1 ≠ rB by omega, h0 s1 (by omega) (by omega)])
        (by simp [regs4', show s2 ≠ rA by omega, show s2 ≠ rB by omega, h0 s2 (by omega) (by omega)])
      let regs5 := upd regs4' (base + 1) (Nat.pair (regs4' rA) (regs4' rB))
      have h6 := runsTo_clearProg rA regs5
      have h7 := runsTo_clearProg rB (upd regs5 rA 0)
      refine runsTo_congr (runsTo_seq h1 (runsTo_seq h2 (runsTo_seq h3 (runsTo_seq h4
        (runsTo_seq h5 (runsTo_seq h6 h7)))))) ?_
      funext x
      by_cases hxB : x = rB
      · subst hxB; simp [h0 rB (by omega) (by omega), show rB ≠ base + 1 by omega]
      · by_cases hxA : x = rA
        · subst hxA; simp [h0 rA (by omega) (by omega), show rA ≠ base + 1 by omega, show rA ≠ rB by omega]
        · by_cases hx1 : x = base + 1
          · subst hx1; simp [regs5, regs4', hxA, hxB, show rA ≠ rB by omega]
          · simp [regs5, regs4', hxB, hxA, hx1]
  | @comp f g _ _ ihf ihg =>
    intro base hbase
    obtain ⟨wg, pg, hcg⟩ := ihg base hbase
    obtain ⟨wf, pf, hcf⟩ := ihf (base + 1) (by omega)
    let W := max wg (wf + 1)
    let p := seq pg (seq pf (seq (clearProg (base + 1)) (moveAddProg (base + 2) (base + 1))))
    have hwg2 := hcg.1; have hwf2 := hcf.1
    refine ⟨W, p, by omega, ?_, fun regs hz h0 => ?_⟩
    · refine subWF_seq (subWF_mono (by omega) hcg.2.1)
        (subWF_seq (subWF_mono (by omega) hcf.2.1)
          (subWF_seq (subWF_clearProg (by omega)) (subWF_moveAddProg (by omega) (by omega))))
    · have hwf2 := hcf.1
      have h1 := hcg.2.2 regs hz (fun r ha hb => h0 r ha (by omega))
      let r1 := upd regs (base + 1) (g (regs base))
      have h2 := hcf.2.2 r1 (by simp [r1, show (2 : ℕ) ≠ base + 1 by omega, hz])
        (fun r ha hb => by simp [r1, show r ≠ base + 1 by omega, h0 r (by omega) (by omega)])
      have hr1_inp : r1 (base + 1) = g (regs base) := by simp [r1]
      rw [hr1_inp] at h2
      let r2 := upd r1 (base + 2) (f (g (regs base)))
      have h3 := runsTo_clearProg (base + 1) r2
      have h4 := runsTo_moveAddProg (a := base + 2) (b := base + 1) (by omega) (upd r2 (base + 1) 0)
      refine runsTo_congr (runsTo_seq h1 (runsTo_seq h2 (runsTo_seq h3 h4))) ?_
      funext x
      by_cases hx1 : x = base + 1
      · subst hx1; simp [r2, r1, upd]
      · by_cases hx2 : x = base + 2
        · subst hx2; simp [upd, h0 (base + 2) (by omega) (by omega)]
        · simp [r2, r1, upd, hx1, hx2]
  | @prec f g _ _ ihf ihg =>
    intro base hbase
    -- Local slots:
    --   base     = input p
    --   base + 1 = output
    --   base + 2 = rZ
    --   base + 3 = rN (loop counter)
    --   base + 4 = rY (step index 0 .. n-1)
    --   base + 5 = rIH (current accumulator)
    --   base + 6 = rTmp (holds pair y IH)
    --   base + 7 = s0 (scratch)
    --   base + 8 = s1 (scratch)
    --   base + 9 = s2 (scratch)
    --   subBase  = base + 10 (disjoint window for pf and pg!)
    let rZ := base + 2
    let rN := base + 3
    let rY := base + 4
    let rIH := base + 5
    let rTmp := base + 6
    let s0 := base + 7
    let s1 := base + 8
    let s2 := base + 9
    let subB := base + 10
    obtain ⟨wf, pf, hcf⟩ := ihf subB (by omega)
    obtain ⟨wg, pg, hcg⟩ := ihg subB (by omega)
    let W := 10 + max wf wg
    let initF :=
      seq (unpairRegsProg base rZ rN s0 s1 s2 subB)
        (seq (copyAddProg rZ subB s0)
          (seq pf
            (seq (moveAddProg (subB + 1) rIH) (clearProg subB))))
    let loopBody :=
      seq (pairRegsProg rY rIH rTmp s0 s1 s2)
        (seq (pairRegsProg rZ rTmp subB s0 s1 s2)
          (seq pg
            (seq (clearProg rIH)
              (seq (moveAddProg (subB + 1) rIH)
                (seq (clearProg subB) (seq (clearProg rTmp) (incProg rY)))))))
    let p :=
      seq initF
        (seq (repeatProg rN loopBody)
          (seq (moveAddProg rIH (base + 1)) (seq (clearProg rZ) (clearProg rY))))
    refine ⟨W, p, by omega, ?_, fun regs hz h0 => ?_⟩
    · have hwf2 := hcf.1; have hwg2 := hcg.1
      refine subWF_seq
        (subWF_seq (subWF_unpairRegsProg (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega))
          (subWF_seq (subWF_copyAddProg (by omega) (by omega) (by omega))
            (subWF_seq (subWF_mono (by omega) hcf.2.1)
              (subWF_seq (subWF_moveAddProg (by omega) (by omega)) (subWF_clearProg (by omega))))))
        (subWF_seq
          (subWF_repeatProg (by omega) (by omega)
            (subWF_seq (subWF_pairRegsProg (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega))
              (subWF_seq (subWF_pairRegsProg (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega))
                (subWF_seq (subWF_mono (by omega) hcg.2.1)
                  (subWF_seq (subWF_clearProg (by omega))
                    (subWF_seq (subWF_moveAddProg (by omega) (by omega))
                      (subWF_seq (subWF_clearProg (by omega))
                        (subWF_seq (subWF_clearProg (by omega)) (subWF_incProg (by omega))))))))))
          (subWF_seq (subWF_moveAddProg (by omega) (by omega))
            (subWF_seq (subWF_clearProg (by omega)) (subWF_clearProg (by omega)))))
    · have hwf2 := hcf.1; have hwg2 := hcg.1
      set z := (Nat.unpair (regs base)).1
      set n := (Nat.unpair (regs base)).2
      -- Step 1: `initF` sets `rZ = z`, `rN = n`, `rIH = f z`, leaving all other slots clean.
      have hUnp := runsTo_unpairRegsProg
        (src := base) (u := rZ) (v := rN) (cnt := s0) (flag := s1) (ta := s2) (tb := subB)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hz
        (h0 rZ (by omega) (by omega)) (h0 rN (by omega) (by omega))
        (h0 s0 (by omega) (by omega)) (h0 s1 (by omega) (by omega))
        (h0 s2 (by omega) (by omega)) (h0 subB (by omega) (by omega))
      let r1 := upd (upd regs rZ z) rN n
      have hCpyZ := runsTo_copyAddProg (a := rZ) (b := subB) (tmp := s0)
        (by omega) (by omega) (by omega) (regs := r1)
        (by simp [r1, show s0 ≠ rZ by omega, show s0 ≠ rN by omega, h0 s0 (by omega) (by omega)])
      let r2 := upd r1 subB z
      have hCpyZ' : RunsTo (copyAddProg rZ subB s0) r1 r2 := by
        refine runsTo_congr hCpyZ ?_
        funext x
        by_cases hx : x = subB
        · subst hx
          simp [r2, r1, show subB ≠ rZ by omega, show subB ≠ rN by omega,
            show rZ ≠ rN by omega, h0 subB (by omega) (by omega)]
        · simp [r2, hx]
      have hPf := hcf.2.2 r2
        (by simp [r2, r1, show (2 : ℕ) ≠ subB by omega, show (2 : ℕ) ≠ rZ by omega,
          show (2 : ℕ) ≠ rN by omega, hz])
        (fun r ha hb => by
          simp [r2, r1, show r ≠ subB by omega, show r ≠ rZ by omega, show r ≠ rN by omega,
            h0 r (by omega) (by omega)])
      have hr2_sub : r2 subB = z := by simp [r2]
      rw [hr2_sub] at hPf
      let r3 := upd r2 (subB + 1) (f z)
      have hMvIH := runsTo_moveAddProg (a := subB + 1) (b := rIH) (by omega) r3
      let rInit := upd (upd (upd regs rZ z) rN n) rIH (f z)
      have hInitF : RunsTo initF regs rInit := by
        refine runsTo_congr (runsTo_seq hUnp (runsTo_seq hCpyZ' (runsTo_seq hPf
          (runsTo_seq hMvIH (runsTo_clearProg subB _))))) ?_
        funext x
        by_cases hxS : x = subB
        · subst hxS; simp [rInit, show subB ≠ rIH by omega, show subB ≠ rN by omega,
            show subB ≠ rZ by omega, h0 subB (by omega) (by omega)]
        · by_cases hxIH : x = rIH
          · subst hxIH; simp [rInit, r3, r2, r1, show rIH ≠ subB + 1 by omega, show rIH ≠ subB by omega,
              show rIH ≠ rN by omega, show rIH ≠ rZ by omega, h0 rIH (by omega) (by omega)]
          · by_cases hxS1 : x = subB + 1
            · subst hxS1; simp [rInit, show subB + 1 ≠ rIH by omega, show subB + 1 ≠ rN by omega,
                show subB + 1 ≠ rZ by omega, h0 (subB + 1) (by omega) (by omega)]
            · simp [rInit, r3, r2, r1, hxS, hxIH, hxS1]
      -- Step 2: `repeatProg rN loopBody` iterates `n` times.
      let stepFn : (ℕ → ℕ) → (ℕ → ℕ) := fun r =>
        upd (upd r rIH (g (Nat.pair (r rZ) (Nat.pair (r rY) (r rIH))))) rY (r rY + 1)
      let Inv : (ℕ → ℕ) → Prop := fun r =>
        r 2 = 0 ∧ (∀ q, rTmp ≤ q → q < base + W → r q = 0)
      have hLoopStep : ∀ r, Inv r →
          r 2 = 0 ∧ RunsTo loopBody r (stepFn r) ∧ (stepFn r) rN = r rN ∧
          (stepFn r) 2 = 0 ∧ Inv (stepFn r) := by
        intro r hr
        have hq0 : ∀ q, rTmp ≤ q → q < base + W → r q = 0 := hr.2
        have hp1 := runsTo_pairRegsProg (a := rY) (b := rIH) (out := rTmp) (s0 := s0) (s1 := s1) (s2 := s2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hr.1
          (hq0 rTmp (by omega) (by omega)) (hq0 s0 (by omega) (by omega))
          (hq0 s1 (by omega) (by omega)) (hq0 s2 (by omega) (by omega))
        let ra := upd r rTmp (Nat.pair (r rY) (r rIH))
        have hp2 := runsTo_pairRegsProg (a := rZ) (b := rTmp) (out := subB) (s0 := s0) (s1 := s1) (s2 := s2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (regs := ra)
          (by simp [ra, show (2 : ℕ) ≠ rTmp by omega, hr.1])
          (by simp [ra, show subB ≠ rTmp by omega, hq0 subB (by omega) (by omega)])
          (by simp [ra, show s0 ≠ rTmp by omega, hq0 s0 (by omega) (by omega)])
          (by simp [ra, show s1 ≠ rTmp by omega, hq0 s1 (by omega) (by omega)])
          (by simp [ra, show s2 ≠ rTmp by omega, hq0 s2 (by omega) (by omega)])
        let rb := upd ra subB (Nat.pair (r rZ) (Nat.pair (r rY) (r rIH)))
        have hp2' : RunsTo (pairRegsProg rZ rTmp subB s0 s1 s2) ra rb := by
          refine runsTo_congr hp2 ?_
          simp [rb, ra, show rZ ≠ rTmp by omega]
        have hPg := hcg.2.2 rb
          (by simp [rb, ra, show (2 : ℕ) ≠ subB by omega, show (2 : ℕ) ≠ rTmp by omega, hr.1])
          (fun q ha hb => by
            simp [rb, ra, show q ≠ subB by omega, show q ≠ rTmp by omega,
              hq0 q (by omega) (by omega)])
        have hrb_sub : rb subB = Nat.pair (r rZ) (Nat.pair (r rY) (r rIH)) := by simp [rb]
        rw [hrb_sub] at hPg
        have hRunBody : RunsTo loopBody r (stepFn r) := by
          refine runsTo_congr (runsTo_seq hp1 (runsTo_seq hp2' (runsTo_seq hPg
            (runsTo_seq (runsTo_clearProg rIH _)
              (runsTo_seq (runsTo_moveAddProg (a := subB + 1) (b := rIH) (by omega) _)
                (runsTo_seq (runsTo_clearProg subB _)
                  (runsTo_seq (runsTo_clearProg rTmp _) (runsTo_incProg rY _)))))))) ?_
          funext x
          by_cases hxY : x = rY
          · subst hxY; simp [stepFn, rb, ra, show rY ≠ rTmp by omega, show rY ≠ subB by omega,
              show rY ≠ rIH by omega, show rY ≠ subB + 1 by omega]
          · by_cases hxT : x = rTmp
            · subst hxT; simp [stepFn, hxY, show rTmp ≠ rIH by omega, hq0 rTmp (by omega) (by omega)]
            · by_cases hxS : x = subB
              · subst hxS; simp [stepFn, hxY, hxT, show subB ≠ rIH by omega, hq0 subB (by omega) (by omega)]
              · by_cases hxIH : x = rIH
                · subst hxIH; simp [stepFn, hxY, hxT, hxS, show subB + 1 ≠ rIH by omega]
                · by_cases hxS1 : x = subB + 1
                  · subst hxS1; simp [stepFn, hxY, hxT, hxIH, hq0 (subB + 1) (by omega) (by omega)]
                  · simp [stepFn, rb, ra, hxY, hxT, hxS, hxIH, hxS1]
        refine ⟨hr.1, hRunBody,
          by simp [stepFn, show rN ≠ rY by omega, show rN ≠ rIH by omega],
          by simp [stepFn, show (2 : ℕ) ≠ rY by omega, show (2 : ℕ) ≠ rIH by omega, hr.1],
          ⟨by simp [stepFn, show (2 : ℕ) ≠ rY by omega, show (2 : ℕ) ≠ rIH by omega, hr.1],
           fun q hq1 hq2 => by
             simp [stepFn, show q ≠ rY by omega, show q ≠ rIH by omega, hq0 q hq1 hq2]⟩⟩
      have hRep := runsTo_repeatProg (cnt := rN) (body := loopBody) stepFn Inv hLoopStep
        n rInit (by simp [rInit, show rN ≠ rIH by omega])
        ⟨by simp [rInit, show (2 : ℕ) ≠ rN by omega, show (2 : ℕ) ≠ rIH by omega,
          show (2 : ℕ) ≠ rZ by omega, hz],
         fun q hq1 hq2 => by
           simp [rInit, show q ≠ rN by omega, show q ≠ rIH by omega,
             show q ≠ rZ by omega, h0 q (by omega) hq2]⟩
        (fun m r _ h => ⟨by simpa [show (2 : ℕ) ≠ rN by omega] using h.1,
          fun q hq1 hq2 => by simpa [show q ≠ rN by omega] using h.2 q hq1 hq2⟩)
        (fun m r => by
          funext x
          by_cases hxN : x = rN
          · subst hxN; simp [stepFn, show rN ≠ rY by omega, show rN ≠ rIH by omega]
          · by_cases hxY : x = rY
            · subst hxY; simp [stepFn, show rY ≠ rN by omega]
            · by_cases hxIH : x = rIH
              · subst hxIH; simp [stepFn, upd, hxY, show rIH ≠ rN by omega, show rZ ≠ rN by omega,
                  show rY ≠ rN by omega]
              · simp [stepFn, hxN, hxY, hxIH])
      have hRec : ∀ k (r : ℕ → ℕ), r rZ = z → r rY = 0 → r rIH = f z →
          stepFn^[k] r =
            upd (upd r rIH (k.rec (f z) (fun y IH => g (Nat.pair z (Nat.pair y IH))))) rY k := by
        intro k
        induction k with
        | zero =>
          intro r _ hy0 hih0
          change r = upd (upd r rIH (f z)) rY 0
          rw [← hih0, upd_id, ← hy0, upd_id]
        | succ k ih =>
          intro r hz' hy0 hih0
          rw [Function.iterate_succ_apply', ih r hz' hy0 hih0]
          funext x
          by_cases hxY : x = rY
          · subst hxY; simp [stepFn]
          · by_cases hxIH : x = rIH
            · subst hxIH
              simp [stepFn, hxY, show rZ ≠ rY by omega, show rZ ≠ rIH by omega, hz']
            · simp [stepFn, hxY, hxIH]
      have hrInit0 : upd rInit rN 0 = upd (upd regs rZ z) rIH (f z) := by
        funext x
        by_cases hxN : x = rN
        · subst hxN; simp [rInit, show rN ≠ rIH by omega, show rN ≠ rZ by omega,
            h0 rN (by omega) (by omega)]
        · simp [rInit, upd, hxN]
      rw [hrInit0, hRec n _ (by simp [show rZ ≠ rIH by omega])
        (by simp [show rY ≠ rIH by omega, show rY ≠ rZ by omega, h0 rY (by omega) (by omega)])
        (by simp)] at hRep
      refine runsTo_congr (runsTo_seq hInitF (runsTo_seq hRep
        (runsTo_seq (runsTo_moveAddProg (a := rIH) (b := base + 1) (by omega) _)
          (runsTo_seq (runsTo_clearProg rZ _) (runsTo_clearProg rY _))))) ?_
      funext x
      by_cases hxY : x = rY
      · subst hxY; simp [show rY ≠ base + 1 by omega, h0 rY (by omega) (by omega)]
      · by_cases hxZ : x = rZ
        · subst hxZ; simp [show rZ ≠ base + 1 by omega, h0 rZ (by omega) (by omega)]
        · by_cases hx1 : x = base + 1
          · subst hx1
            simp only [Nat.unpaired, upd, show base + 1 ≠ rY by omega, show base + 1 ≠ rZ by omega,
              ↓reduceIte, show base + 1 ≠ rIH by omega, h0 (base + 1) (by omega) (by omega),
              Nat.zero_add, show rIH ≠ rY by omega]
            rfl
          · by_cases hxIH : x = rIH
            · subst hxIH; simp [hxY, hxZ, hx1, h0 rIH (by omega) (by omega)]
            · simp [hxY, hxZ, hx1, hxIH]

/-! ### 6. Halting search compiler `compileProg c n : FinProg` -/

theorem acceptsWithin_natPrimrec (c : Code) :
    Nat.Primrec (fun p : ℕ => if QueueHardness.acceptsWithin c p.unpair.1 p.unpair.2 then 1 else 0) := by
  have h1 : Primrec (fun p : ℕ => QueueHardness.acceptsWithin c p.unpair.1 p.unpair.2) :=
    (QueueHardness.acceptsWithin_primrec c).comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have h2 : Primrec (fun p : ℕ => if QueueHardness.acceptsWithin c p.unpair.1 p.unpair.2 then 1 else 0) :=
    (Primrec.cond h1 (Primrec.const 1) (Primrec.const 0)).of_eq fun p => by
      cases QueueHardness.acceptsWithin c p.unpair.1 p.unpair.2 <;> rfl
  exact Primrec.nat_iff.mp h2

/-- Fixed subroutine compiling `acceptsWithin c` at register window `[3, 3 + accWidth c)`. -/
noncomputable def accSpec (c : Code) :
    { pair : ℕ × Prog //
      5 ≤ pair.1 ∧
      Computes (fun p => if QueueHardness.acceptsWithin c p.unpair.1 p.unpair.2 then 1 else 0)
        3 pair.1 pair.2 } :=
  let h := natPrimrec_computable (acceptsWithin_natPrimrec c) 3 (by omega)
  let w := Classical.choose h
  let hw := Classical.choose_spec h
  let p := Classical.choose hw
  let hp := Classical.choose_spec hw
  ⟨(max 5 w, p), le_max_left 5 w, computes_widen (le_max_right 5 w) hp⟩

noncomputable def bodyNRegs (c : Code) : ℕ := 3 + (accSpec c).1.1

/-- Fixed loop body (independent of input `n`):
- `reg 0` holds input `n` (preserved forever)
- `reg 1` holds monotone clock `k` (starts at `0`, incremented by `1` each iteration)
- `reg 2` holds permanent `0`
- `reg 3` receives `Nat.pair n k`; `reg 4` receives `acceptsWithin c n k`; `regs 5..` are scratch.
If `reg 4 > 0`, jumps to `.halt`; else increments `reg 1` and loops to `0`. -/
noncomputable def bodyPrefix (c : Code) : Prog :=
  seq (pairRegsProg 0 1 3 5 6 7) (seq (accSpec c).1.2 (clearProg 3))

noncomputable def bodyCode (c : Code) : Prog :=
  let pre := bodyPrefix c
  pre ++ [.dec 4 (pre.length + 2) (pre.length + 1), .inc 1 0, .halt]

/-- Compile `(c, n)` into a `FinProg` by prepending `n` `INC 0` instructions to `bodyCode c`. -/
noncomputable def compileProg (c : Code) (n : ℕ) : FinProg :=
  ⟨bodyNRegs c,
   (List.range n).map (fun i => Instr.inc 0 (i + 1)) ++ shiftProg n (bodyCode c),
   0⟩

theorem bodyPrefix_subWF (c : Code) : SubWF (bodyNRegs c) (bodyPrefix c) := by
  have hw5 : 5 ≤ (accSpec c).1.1 := (accSpec c).2.1
  have hcomp := (accSpec c).2.2
  dsimp only [bodyPrefix, bodyNRegs]
  refine subWF_seq (subWF_pairRegsProg (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
    (subWF_seq hcomp.2.1 (subWF_clearProg (by omega)))

theorem compileProg_wf (c : Code) (n : ℕ) : (compileProg c n).WF := by
  have hw5 : 5 ≤ (accSpec c).1.1 := (accSpec c).2.1
  have hN : 8 ≤ bodyNRegs c := by dsimp only [bodyNRegs]; omega
  have hBLen : (bodyCode c).length = (bodyPrefix c).length + 3 := by simp [bodyCode]
  have hLen : (compileProg c n).code.length = n + (bodyCode c).length := by
    simp [compileProg]
  refine ⟨by dsimp only [compileProg]; omega, by rw [hLen, hBLen]; dsimp only [compileProg]; omega, ?_⟩
  intro l hl
  dsimp only [compileProg, FinProg.prog] at hl ⊢
  by_cases hlt : l < n
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_range hlt]
    simp [hBLen]; omega
  · have hidx : l - n < (bodyCode c).length := by simp at hl; omega
    rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
      shiftProg, List.getElem?_map, List.getElem?_eq_getElem hidx]
    simp only [Option.map_some, Option.getD_some]
    set pre := bodyPrefix c
    have hpreLen : pre.length = (bodyPrefix c).length := rfl
    by_cases hp : l - n < pre.length
    · have hget : (bodyCode c)[l - n] = pre[l - n] := by
        dsimp only [bodyCode]; rw [List.getElem_append_left hp]
      rw [hget]
      have hwf := bodyPrefix_subWF c (l - n) hp
      rw [List.getElem?_eq_getElem hp] at hwf; dsimp only [Option.getD_some] at hwf
      cases h : pre[l - n] with
      | halt => simp [shiftInstr]
      | inc r next =>
        rw [h] at hwf; simp only [shiftInstr, List.length_append, List.length_map, List.length_range, hBLen]
        exact ⟨hwf.1, by omega⟩
      | dec r sp sz =>
        rw [h] at hwf; simp only [shiftInstr, List.length_append, List.length_map, List.length_range, hBLen]
        exact ⟨hwf.1, by omega, by omega⟩
    · by_cases h0 : l - n = pre.length
      · have hget : (bodyCode c)[l - n] = .dec 4 (pre.length + 2) (pre.length + 1) := by
          have hq : (bodyCode c)[l - n]? = some (.dec 4 (pre.length + 2) (pre.length + 1)) := by
            dsimp only [bodyCode]; rw [List.getElem?_append_right (by omega), h0, Nat.sub_self]; rfl
          rw [List.getElem?_eq_getElem hidx] at hq; exact Option.some.inj hq
        rw [hget]; simp only [shiftInstr, List.length_append, List.length_map, List.length_range, hBLen]
        exact ⟨by omega, by omega, by omega⟩
      · by_cases h1 : l - n = pre.length + 1
        · have hget : (bodyCode c)[l - n] = .inc 1 0 := by
            have hq : (bodyCode c)[l - n]? = some (.inc 1 0) := by
              dsimp only [bodyCode]; rw [List.getElem?_append_right (by omega), h1, Nat.add_sub_cancel_left]; rfl
            rw [List.getElem?_eq_getElem hidx] at hq; exact Option.some.inj hq
          rw [hget]; simp only [shiftInstr, List.length_append, List.length_map, List.length_range, hBLen]
          exact ⟨by omega, by omega⟩
        · have h2 : l - n = pre.length + 2 := by rw [hBLen, ← hpreLen] at hidx; omega
          have hget : (bodyCode c)[l - n] = .halt := by
            have hq : (bodyCode c)[l - n]? = some .halt := by
              dsimp only [bodyCode]; rw [List.getElem?_append_right (by omega), h2, Nat.add_sub_cancel_left]; rfl
            rw [List.getElem?_eq_getElem hidx] at hq; exact Option.some.inj hq
          rw [hget]; simp [shiftInstr]

private def clockRegs (n k : ℕ) : ℕ → ℕ :=
  fun r => if r = 0 then n else if r = 1 then k else 0

private theorem compileProg_load_prefix (c : Code) (n : ℕ) :
    (codeStep (compileProg c n).code)^[n] (0, fun _ => 0) = (n, clockRegs n 0) := by
  suffices ∀ j ≤ n, (codeStep (compileProg c n).code)^[j] (0, fun _ => 0) = (j, clockRegs j 0) by
    exact this n le_rfl
  intro j hj
  induction j with
  | zero =>
    refine Prod.ext rfl ?_
    funext r; by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> simp [clockRegs, h0, h1]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hget : (compileProg c n).code[j]? = some (.inc 0 (j + 1)) := by
      dsimp only [compileProg]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_range (by omega)]
      simp
    unfold codeStep; rw [hget]; dsimp only [Option.getD_some]
    refine Prod.ext rfl ?_
    funext r; by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> simp [clockRegs, h0, h1]

private theorem bodyPrefix_step (c : Code) (n k : ℕ) :
    RunsTo (bodyPrefix c) (clockRegs n k)
      (upd (clockRegs n k) 4 (if QueueHardness.acceptsWithin c n k then 1 else 0)) := by
  have hw5 : 5 ≤ (accSpec c).1.1 := (accSpec c).2.1
  have hcomp := (accSpec c).2.2
  have hp := runsTo_pairRegsProg (a := 0) (b := 1) (out := 3) (s0 := 5) (s1 := 6) (s2 := 7)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (regs := clockRegs n k)
    (by simp [clockRegs]) (by simp [clockRegs]) (by simp [clockRegs])
    (by simp [clockRegs]) (by simp [clockRegs])
  let r1 := upd (clockRegs n k) 3 (Nat.pair n k)
  have hp' : RunsTo (pairRegsProg 0 1 3 5 6 7) (clockRegs n k) r1 := by
    refine runsTo_congr hp ?_
    simp [r1, clockRegs]
  have hacc := hcomp.2.2 r1 (by simp [r1, clockRegs])
    (fun r ha hb => by simp [r1, clockRegs, show r ≠ 3 by omega, show r ≠ 0 by omega, show r ≠ 1 by omega])
  have hr1_3 : r1 3 = Nat.pair n k := by simp [r1]
  dsimp only at hacc
  rw [hr1_3, Nat.unpair_pair] at hacc
  dsimp only at hacc
  have hclr := runsTo_clearProg 3 (upd r1 4 (if QueueHardness.acceptsWithin c n k then 1 else 0))
  refine runsTo_congr (runsTo_seq hp' (runsTo_seq hacc hclr)) ?_
  funext x
  by_cases hx3 : x = 3
  · subst hx3; simp [clockRegs]
  · by_cases hx4 : x = 4
    · subst hx4; simp [r1]
    · simp [r1, hx3, hx4]

private theorem compileProg_sub_bodyPrefix (c : Code) (n : ℕ) :
    ∀ i < (bodyPrefix c).length,
      (compileProg c n).code[n + i]? = some (shiftInstr n ((bodyPrefix c)[i]?.getD .halt)) := by
  intro i hi
  dsimp only [compileProg]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
    Nat.add_sub_cancel_left, shiftProg, List.getElem?_map]
  have hget : (bodyCode c)[i]? = (bodyPrefix c)[i]? := by
    dsimp only [bodyCode]; rw [List.getElem?_append_left hi]
  rw [hget, List.getElem?_eq_getElem hi]; simp

private theorem compileProg_iter_false (c : Code) (n k : ℕ)
    (hf : QueueHardness.acceptsWithin c n k = false) :
    ∃ t, (codeStep (compileProg c n).code)^[t] (n, clockRegs n k) = (n, clockRegs n (k + 1)) := by
  set code := (compileProg c n).code
  set pre := bodyPrefix c
  obtain ⟨kp, hkp, hltp⟩ := bodyPrefix_step c n k
  rw [hf] at hkp; simp only [Bool.false_eq_true, ↓reduceIte] at hkp
  have he := exec_embed (code := code) (p := pre) (off := n) (compileProg_sub_bodyPrefix c n) hltp
  simp only [Nat.add_zero] at he; rw [hkp] at he
  have hdec : code[n + pre.length]? = some (.dec 4 (n + (pre.length + 2)) (n + (pre.length + 1))) := by
    dsimp only [code, compileProg]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, shiftProg, List.getElem?_map]
    have hget : (bodyCode c)[pre.length]? = some (.dec 4 (pre.length + 2) (pre.length + 1)) := by
      dsimp only [bodyCode]; rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rw [hget]; rfl
  have hinc : code[n + (pre.length + 1)]? = some (.inc 1 (n + 0)) := by
    dsimp only [code, compileProg]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, shiftProg, List.getElem?_map]
    have hget : (bodyCode c)[pre.length + 1]? = some (.inc 1 0) := by
      dsimp only [bodyCode, pre]; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
    rw [hget]; rfl
  have hs1 : codeStep code (n + pre.length, upd (clockRegs n k) 4 0) =
      (n + (pre.length + 1), upd (clockRegs n k) 4 0) := by
    unfold codeStep; rw [hdec]; simp
  have hs2 : codeStep code (n + (pre.length + 1), upd (clockRegs n k) 4 0) =
      (n, clockRegs n (k + 1)) := by
    unfold codeStep; rw [hinc]; simp only [Option.getD_some, Nat.add_zero]
    refine Prod.ext rfl ?_
    funext x
    by_cases hx1 : x = 1
    · subst hx1; simp [clockRegs]
    · by_cases hx4 : x = 4
      · subst hx4; simp [clockRegs]
      · simp [clockRegs, hx1, hx4]
  refine ⟨kp + 2, ?_⟩
  rw [show kp + 2 = 1 + (1 + kp) by omega, Function.iterate_add_apply, Function.iterate_one,
    Function.iterate_add_apply, Function.iterate_one, he, hs1, hs2]

private theorem compileProg_iter_true (c : Code) (n k : ℕ)
    (ht : QueueHardness.acceptsWithin c n k = true) :
    ∃ t, ((codeStep (compileProg c n).code)^[t] (n, clockRegs n k)).1 = n + ((bodyPrefix c).length + 2) := by
  set code := (compileProg c n).code
  set pre := bodyPrefix c
  obtain ⟨kp, hkp, hltp⟩ := bodyPrefix_step c n k
  rw [ht] at hkp; simp only [↓reduceIte] at hkp
  have he := exec_embed (code := code) (p := pre) (off := n) (compileProg_sub_bodyPrefix c n) hltp
  simp only [Nat.add_zero] at he; rw [hkp] at he
  have hdec : code[n + pre.length]? = some (.dec 4 (n + (pre.length + 2)) (n + (pre.length + 1))) := by
    dsimp only [code, compileProg]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, shiftProg, List.getElem?_map]
    have hget : (bodyCode c)[pre.length]? = some (.dec 4 (pre.length + 2) (pre.length + 1)) := by
      dsimp only [bodyCode]; rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rw [hget]; rfl
  refine ⟨kp + 1, ?_⟩
  rw [show kp + 1 = 1 + kp by omega, Function.iterate_add_apply, Function.iterate_one, he]
  unfold codeStep; rw [hdec]; simp

private theorem compileProg_halt_at (c : Code) (n : ℕ) :
    (compileProg c n).prog (n + ((bodyPrefix c).length + 2)) = .halt := by
  dsimp only [compileProg, FinProg.prog]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
    Nat.add_sub_cancel_left, shiftProg, List.getElem?_map]
  have hget : (bodyCode c)[(bodyPrefix c).length + 2]? = some .halt := by
    dsimp only [bodyCode]; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
  rw [hget]; rfl

theorem compileProg_reach_clock (c : Code) (n : ℕ) :
    ∀ k, (∀ j < k, QueueHardness.acceptsWithin c n j = false) →
      ∃ t, (codeStep (compileProg c n).code)^[t] (0, fun _ => 0) = (n, clockRegs n k) := by
  intro k
  induction k with
  | zero =>
    intro _; exact ⟨n, compileProg_load_prefix c n⟩
  | succ k ih =>
    intro hall
    obtain ⟨t1, ht1⟩ := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
    obtain ⟨t2, ht2⟩ := compileProg_iter_false c n k (hall k (Nat.lt_succ_self k))
    exact ⟨t1 + t2, by rw [Nat.add_comm, Function.iterate_add_apply, ht1, ht2]⟩

theorem compileProg_halts_of_halts (c : Code) (n : ℕ) (hh : QueueHardness.Halts c n) :
    ∃ t, (compileProg c n).prog (((codeStep (compileProg c n).code)^[t] (0, fun _ => 0)).1) = .halt := by
  have hex : ∃ k, QueueHardness.acceptsWithin c n k = true :=
    (QueueHardness.halts_iff_acceptsWithin c n).mp hh
  classical
  let k0 := Nat.find hex
  have hk0 : QueueHardness.acceptsWithin c n k0 = true := Nat.find_spec hex
  have hlt : ∀ j < k0, QueueHardness.acceptsWithin c n j = false := fun j hj => by
    have hn : ¬ QueueHardness.acceptsWithin c n j = true := Nat.find_min hex hj
    cases h : QueueHardness.acceptsWithin c n j <;> simp_all
  obtain ⟨t1, ht1⟩ := compileProg_reach_clock c n k0 hlt
  obtain ⟨t2, ht2⟩ := compileProg_iter_true c n k0 hk0
  refine ⟨t1 + t2, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, ht1, ht2]
  exact compileProg_halt_at c n

theorem compileProg_unbounded_of_not_halts (c : Code) (n : ℕ) (hnh : ¬ QueueHardness.Halts c n) :
    ∀ M : ℕ, ∃ t r : ℕ, r < (compileProg c n).nRegs ∧
      M < ((codeStep (compileProg c n).code)^[t] (0, fun _ => 0)).2 r := by
  have hall : ∀ j, QueueHardness.acceptsWithin c n j = false := fun j => by
    cases h : QueueHardness.acceptsWithin c n j
    · rfl
    · exact absurd ((QueueHardness.halts_iff_acceptsWithin c n).mpr ⟨j, h⟩) hnh
  intro M
  obtain ⟨t, ht⟩ := compileProg_reach_clock c n (M + 1) (fun j _ => hall j)
  have hw5 : 5 ≤ (accSpec c).1.1 := (accSpec c).2.1
  refine ⟨t, 1, by dsimp only [compileProg, bodyNRegs]; omega, ?_⟩
  rw [ht]; simp [clockRegs]

#print axioms compileProg_wf
#print axioms compileProg_halts_of_halts
#print axioms compileProg_unbounded_of_not_halts

end QueueCircuit

