import NetworkFrame

/-! End-to-end simulation of a finite register-machine program `P : FinProg`
by `compiledNetwork P` under both simultaneous-event orders (`arrivalsFirst`
and `oldWaitersFirst`). Proves both directions:
1. Halting `P` implies `Challenge.bounded (compiledNetwork P) o`.
2. Unbounded register growth in `P` implies `¬ Challenge.bounded (compiledNetwork P) o`. -/

namespace QueueCircuit

open Challenge QueueLocal QueueController

/-! ### Abstract register-machine semantics for `FinProg` -/

structure RegState where
  pc : ℕ
  regs : ℕ → ℕ

def regInit (P : FinProg) : RegState :=
  ⟨P.entry, fun _ => 0⟩

def regStep (P : FinProg) (s : RegState) : RegState :=
  match P.prog s.pc with
  | .halt => s
  | .inc addr next => ⟨next, fun r => if r = addr then s.regs r + 1 else s.regs r⟩
  | .dec addr nextPos nextZero =>
    if s.regs addr = 0 then ⟨nextZero, s.regs⟩
    else ⟨nextPos, fun r => if r = addr then s.regs r - 1 else s.regs r⟩

def regRun (P : FinProg) (k : ℕ) : RegState :=
  (regStep P)^[k] (regInit P)

def regHalts (P : FinProg) : Prop :=
  ∃ k, P.prog (regRun P k).pc = .halt

theorem regRun_pc_lt {P : FinProg} (hP : P.WF) (k : ℕ) :
    (regRun P k).pc < P.code.length := by
  induction k with
  | zero => exact hP.2.1
  | succ k ih =>
    rw [regRun, Function.iterate_succ_apply']
    change (regStep P (regRun P k)).pc < P.code.length
    have hprog := hP.2.2 (regRun P k).pc ih
    unfold regStep
    cases hpi : P.prog (regRun P k).pc with
    | halt => exact ih
    | inc addr next => rw [hpi] at hprog; exact hprog.2
    | dec addr sp sz =>
      rw [hpi] at hprog
      dsimp only
      by_cases h0 : (regRun P k).regs addr = 0
      · rw [if_pos h0]; exact hprog.2.2
      · rw [if_neg h0]; exact hprog.2.1

/-! ### Register-level invariants across frame steps -/

/-- Non-addressed (or halted) register invariant: constant run length `L ≥ 1`,
positive remaining frames in `.mid`, and `.hold` command (or Frame-1 `.inc` at `start 0 []`). -/
def RegHoldOk (pc : PairControl) (rc : RegCut) (L : ℕ) : Prop :=
  1 ≤ L ∧
  rc.len pc = L ∧
  (∀ b dPrev w done rem, rc = .mid b dPrev w done rem → 1 ≤ rem) ∧
  ((pc.cmd = .hold ∧ ∀ n v0, rc = .start n v0 → 1 ≤ n) ∨
   (pc.cmd = .inc ∧ rc = .start 0 []))

private theorem regHoldOk_fit {pc : PairControl} {rc : RegCut} {L : ℕ} :
    RegHoldOk pc rc L →
    match rc with
    | .start n _ => pc.cmd.offset ≤ n + 1
    | .mid _ _ _ _ _ => True := by
  intro h
  cases rc with
  | start n v0 =>
    rcases h.2.2.2 with ⟨hc, hn⟩ | ⟨hc, heq⟩
    · have h1 := hn n v0 rfl; rw [hc]; simp [Command.offset]; omega
    · cases heq; rw [hc]; simp [Command.offset]
  | mid _ _ _ _ _ => trivial

private theorem regHoldOk_step {C : GateCircuit} {r : ℕ} {pc pc' : PairControl}
    {rc rc' : RegCut} {L : ℕ} :
    RegHoldOk pc rc L →
    (rc.isStart = true → pc'.cmd = .hold) →
    (rc.isStart = false → pc' = pc) →
    (match rc with
      | .start n _ =>
        let m := n + 2 - pc.cmd.offset
        let kOld := 2 * r + if pc.sender then 1 else 0
        if m = 1 then rc' = .start 1 [⟨stMain C kOld, [clsH C kOld], 1⟩]
        else ∃ b' dPrev' wf, rc' = .mid b' dPrev' wf 1 (m - 1)
      | .mid _ _ _ done rem =>
        let kNew := otherSide (2 * r + if pc.sender then 1 else 0)
        if rem = 1 then rc' = .start (done + 1) [⟨stMain C kNew, [clsH C kNew], 1⟩]
        else ∃ b' dPrev' wf, rc' = .mid b' dPrev' wf (done + 1) (rem - 1)) →
    RegHoldOk pc' rc' L := by
  intro h hcmd hkeep htrans
  rcases h with ⟨hL, hlen, hremPos, hcase⟩
  cases rc with
  | start n v0 =>
    have hc' : pc'.cmd = .hold := hcmd rfl
    have hm : n + 2 - pc.cmd.offset = L := hlen
    dsimp only at htrans
    rw [hm] at htrans
    by_cases hL1 : L = 1
    · rw [if_pos hL1] at htrans
      rw [htrans]
      refine ⟨hL, ?_, (fun _ _ _ _ _ heq => by cases heq), Or.inl ⟨hc', fun _ _ heq => by cases heq; omega⟩⟩
      simp [RegCut.len, hc', Command.offset, hL1]
    · rw [if_neg hL1] at htrans
      obtain ⟨b', dPrev', wf, hrc'⟩ := htrans
      rw [hrc']
      refine ⟨hL, ?_, (fun _ _ _ _ _ heq => by cases heq; omega), Or.inl ⟨hc', fun _ _ heq => by cases heq⟩⟩
      simp [RegCut.len]; omega
  | mid b dPrev w done rem =>
    have hrem1Le : 1 ≤ rem := hremPos b dPrev w done rem rfl
    have hpc' : pc' = pc := hkeep rfl
    have hc : pc.cmd = .hold := by
      rcases hcase with ⟨hc, _⟩ | ⟨_, heq⟩
      · exact hc
      · cases heq
    have hc' : pc'.cmd = .hold := by rw [hpc', hc]
    have hsum : done + rem = L := hlen
    dsimp only at htrans
    by_cases hrem1 : rem = 1
    · rw [if_pos hrem1] at htrans
      rw [htrans]
      refine ⟨hL, ?_, (fun _ _ _ _ _ heq => by cases heq), Or.inl ⟨hc', fun _ _ heq => by cases heq; omega⟩⟩
      simp [RegCut.len, hc', Command.offset]; omega
    · rw [if_neg hrem1] at htrans
      obtain ⟨b', dPrev', wf, hrc'⟩ := htrans
      rw [hrc']
      refine ⟨hL, ?_, (fun _ _ _ _ _ heq => by cases heq; omega), Or.inl ⟨hc', fun _ _ heq => by cases heq⟩⟩
      simp [RegCut.len]; omega

/-- Addressed register waiting in `.mid` before its next switch, with fixed command `cmd`
and run length `L ≥ 1`. -/
private theorem wait_addr_to_start {P : FinProg} (hP : P.WF) (o : EventOrder)
    {addr : ℕ} (haddr : addr < P.nRegs)
    {isDec : Bool} {sp sz : ℕ}
    {L : ℕ} (_hL : 1 ≤ L) (cmd : Command) (_hdec : cmd = .dec → 2 ≤ L)
    {regs : ℕ → ℕ}
    {rem : ℕ} :
    ∀ {f : ℕ} {x : QueueController.State ℕ ℕ} {rcs : ℕ → RegCut}
      {b dPrev : ℕ} {w : List Job} {done : ℕ},
      FrameCut P o f x rcs →
      (P.prog x.pc = .inc addr sp ∧ isDec = false ∨
       P.prog x.pc = .dec addr sp sz ∧ isDec = true) →
      (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x.pair r) (rcs r) (regs r + 1)) →
      (x.pair addr).cmd = cmd →
      rcs addr = .mid b dPrev w done rem →
      done + rem = L →
      1 ≤ rem →
      ∃ (f' : ℕ) (x' : QueueController.State ℕ ℕ) (rcs' : ℕ → RegCut) (v0' : List Service),
        f < f' ∧
        FrameCut P o f' x' rcs' ∧
        x'.pc = x.pc ∧
        x'.phase = x.phase ∧
        x'.tookZero = x.tookZero ∧
        x'.justStarted = false ∧
        (x'.pair addr).cmd = cmd ∧
        rcs' addr = .start L v0' ∧
        (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x'.pair r) (rcs' r) (regs r + 1)) := by
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h1; omega
  | succ rem ih =>
    intro f x rcs b dPrev w done hf hprog hOthers hcmd hrcA hsum _
    have hFit : ∀ r < P.nRegs,
        match rcs r with
        | .start n _ => (x.pair r).cmd.offset ≤ n + 1
        | .mid _ _ _ _ _ => True := by
      intro r hr
      by_cases hra : r = addr
      · subst hra; rw [hrcA]; trivial
      · exact regHoldOk_fit (hOthers r hr hra)
    obtain ⟨rcs1, hf1, htrans⟩ := frame_step hP o hf hFit
    set rep : ℕ → Bool → Bool := fun r side => (rcs r).isStart && (side == !(x.pair r).sender)
    set y := QueueController.step P.prog P.entry x rep
    have hswA : QueueController.switches x rep addr = false := by
      simp [QueueController.switches, rep, hrcA, RegCut.isStart]
    have hyMeta : y.pc = x.pc ∧ y.phase = x.phase ∧ y.tookZero = x.tookZero ∧ y.justStarted = false := by
      dsimp only [y, QueueController.step]
      rw [hf.1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hprog with ⟨hp, _⟩ | ⟨hp, _⟩ <;>
        rw [hp] <;> simp [QueueController.runAddressed, hswA]
    have hyAddr : y.pair addr = x.pair addr :=
      QueueController.step_keeps_nonswitch P.prog P.entry x rep addr hf.1 hswA
    have hOthers1 : ∀ r < P.nRegs, r ≠ addr → RegHoldOk (y.pair r) (rcs1 r) (regs r + 1) := by
      intro r hr hra
      refine regHoldOk_step (hOthers r hr hra) ?_ ?_ (htrans r hr)
      · intro hst
        have hswR : QueueController.switches x rep r = true := by
          simp [QueueController.switches, rep, hst]
        dsimp only [y, QueueController.step]
        rw [hf.1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases hprog with ⟨hp, _⟩ | ⟨hp, _⟩ <;>
          rw [hp] <;> simp [QueueController.runAddressed, hswA, QueueController.nextPair, hswR, hra]
      · intro hnst
        exact QueueController.step_keeps_nonswitch P.prog P.entry x rep r hf.1
          (by simp [QueueController.switches, rep, hnst])
    have htrA := htrans addr haddr
    rw [hrcA] at htrA; dsimp only at htrA
    by_cases hrem0 : rem = 0
    · subst hrem0
      rw [if_pos rfl] at htrA
      rw [show done + 1 = L by omega] at htrA
      exact ⟨f + 1, y, rcs1, _, by omega, hf1, hyMeta.1, hyMeta.2.1, hyMeta.2.2.1, hyMeta.2.2.2,
        by rw [hyAddr, hcmd], htrA, hOthers1⟩
    · rw [if_neg (by omega)] at htrA
      obtain ⟨b', dPrev', wf, hrc1A⟩ := htrA
      simp only [Nat.add_sub_cancel] at hrc1A
      have hprog1 : P.prog y.pc = .inc addr sp ∧ isDec = false ∨
          P.prog y.pc = .dec addr sp sz ∧ isDec = true := by
        rw [hyMeta.1]; exact hprog
      obtain ⟨f', x', rcs', v0', hlt, hf', hpc', hph', htz', hjs', hcmd', hrc', hOth'⟩ :=
        ih hf1 hprog1 hOthers1 (by rw [hyAddr, hcmd]) hrc1A (by omega) (by omega)
      exact ⟨f', x', rcs', v0', by omega, hf', by rw [hpc', hyMeta.1], by rw [hph', hyMeta.2.1],
        by rw [htz', hyMeta.2.2.1], hjs', hcmd', hrc', hOth'⟩

/-! ### Phase-`.first` synchronization with `regRun` -/

/-- Exact synchronization between the network cut at frame `f ≥ 1` and abstract
register-machine state `s` at phase `.first`. -/
def SyncFirst (P : FinProg) (o : EventOrder) (f : ℕ)
    (x : QueueController.State ℕ ℕ) (rcs : ℕ → RegCut) (s : RegState) : Prop :=
  1 ≤ f ∧
  FrameCut P o f x rcs ∧
  x.pc = s.pc ∧
  x.phase = .first ∧
  x.justStarted = false ∧
  (∀ r < P.nRegs, RegHoldOk (x.pair r) (rcs r) (s.regs r + 1))

theorem syncFirst_init {P : FinProg} (hP : P.WF) (o : EventOrder) :
    SyncFirst P o 1 (QueueController.initial P.entry) (fun _ => RegCut.start 0 []) (regInit P) := by
  refine ⟨le_rfl, frame0_closed hP o, rfl, rfl, rfl, fun r _ => ?_⟩
  refine ⟨le_rfl, ?_, (fun _ _ _ _ _ heq => by cases heq), Or.inr ⟨rfl, rfl⟩⟩
  simp [RegCut.len, QueueController.initial, Command.offset, regInit]

/-- One frame step from a halted `SyncFirst` cut stays in `SyncFirst` at the same `s`. -/
theorem syncFirst_halt_step {P : FinProg} (hP : P.WF) (o : EventOrder)
    {f : ℕ} {x : QueueController.State ℕ ℕ} {rcs : ℕ → RegCut} {s : RegState}
    (hs : SyncFirst P o f x rcs s) (hh : P.prog s.pc = .halt) :
    ∃ (x' : QueueController.State ℕ ℕ) (rcs' : ℕ → RegCut),
      SyncFirst P o (f + 1) x' rcs' s := by
  obtain ⟨hf1, hfc, hpc, hph, _, hRegs⟩ := hs
  have hFit : ∀ r < P.nRegs,
      match rcs r with
      | .start n _ => (x.pair r).cmd.offset ≤ n + 1
      | .mid _ _ _ _ _ => True := fun r hr => regHoldOk_fit (hRegs r hr)
  obtain ⟨rcs', hfc', htrans⟩ := frame_step hP o hfc hFit
  set rep : ℕ → Bool → Bool := fun r side => (rcs r).isStart && (side == !(x.pair r).sender)
  set y := QueueController.step P.prog P.entry x rep
  have hyHalt := QueueController.step_halt P.prog P.entry x rep hfc.1 (by rw [hpc]; exact hh)
  refine ⟨y, rcs', by omega, hfc', by dsimp only [y]; rw [hyHalt]; exact hpc,
    by dsimp only [y]; rw [hyHalt]; exact hph, by dsimp only [y]; rw [hyHalt], fun r hr => ?_⟩
  refine regHoldOk_step (hRegs r hr) ?_ ?_ (htrans r hr)
  · intro hst
    have hsw : QueueController.switches x rep r = true := by simp [QueueController.switches, rep, hst]
    dsimp only [y]; rw [hyHalt]; simp [hsw]
  · intro hnst
    exact QueueController.step_keeps_nonswitch P.prog P.entry x rep r hfc.1
      (by simp [QueueController.switches, rep, hnst])

theorem syncFirst_halt_forever {P : FinProg} (hP : P.WF) (o : EventOrder)
    {f : ℕ} {x : QueueController.State ℕ ℕ} {rcs : ℕ → RegCut} {s : RegState}
    (hs : SyncFirst P o f x rcs s) (hh : P.prog s.pc = .halt) (j : ℕ) :
    ∃ (x' : QueueController.State ℕ ℕ) (rcs' : ℕ → RegCut),
      SyncFirst P o (f + j) x' rcs' s := by
  induction j with
  | zero => exact ⟨x, rcs, hs⟩
  | succ j ih =>
    obtain ⟨xj, rcsj, hsj⟩ := ih
    obtain ⟨x', rcs', hs'⟩ := syncFirst_halt_step hP o hsj hh
    exact ⟨x', rcs', by rwa [Nat.add_assoc] at hs'⟩

/-- Advance one instruction of `regStep P` from a `SyncFirst` cut. -/
theorem syncFirst_step {P : FinProg} (hP : P.WF) (o : EventOrder)
    {f : ℕ} {x : QueueController.State ℕ ℕ} {rcs : ℕ → RegCut} {s : RegState}
    (hs : SyncFirst P o f x rcs s) (hpcLt : s.pc < P.code.length) :
    ∃ (f' : ℕ) (x' : QueueController.State ℕ ℕ) (rcs' : ℕ → RegCut),
      f < f' ∧ SyncFirst P o f' x' rcs' (regStep P s) := by
  have hprogWF := hP.2.2 s.pc hpcLt
  cases hpi : P.prog s.pc with
  | halt =>
    obtain ⟨x', rcs', hs'⟩ := syncFirst_halt_step hP o hs hpi
    refine ⟨f + 1, x', rcs', by omega, ?_⟩
    unfold regStep; rw [hpi]; exact hs'
  | inc addr next =>
    rw [hpi] at hprogWF
    have haddr : addr < P.nRegs := hprogWF.1
    set v := s.regs addr
    obtain ⟨hf1, hfc, hpc, hph, _, hRegs⟩ := hs
    -- Phase 1a: reach `.start` for `addr` in phase `.first`.
    have hP1Start : ∃ (f1 : ℕ) (x1 : QueueController.State ℕ ℕ) (rcs1 : ℕ → RegCut)
        (n1 : ℕ) (v1 : List Service),
        f ≤ f1 ∧ FrameCut P o f1 x1 rcs1 ∧ x1.pc = s.pc ∧ x1.phase = .first ∧
        rcs1 addr = .start n1 v1 ∧ RegHoldOk (x1.pair addr) (rcs1 addr) (v + 1) ∧
        (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x1.pair r) (rcs1 r) (s.regs r + 1)) := by
      cases hrcA : rcs addr with
      | start n0 v0 =>
        exact ⟨f, x, rcs, n0, v0, le_rfl, hfc, hpc, hph, hrcA, hRegs addr haddr,
          fun r hr _ => hRegs r hr⟩
      | mid b dPrev w done rem =>
        have hA := hRegs addr haddr
        have hcmdA : (x.pair addr).cmd = .hold := by
          rcases hA.2.2.2 with ⟨hc, _⟩ | ⟨_, heq⟩
          · exact hc
          · rw [hrcA] at heq; cases heq
        have hsum : done + rem = v + 1 := by
          have := hA.2.1; rw [hrcA] at this; exact this
        have hremPos : 1 ≤ rem := by
          have hm := hfc.2.2.2.1 addr haddr; rw [hrcA] at hm; exact hm.2.2.2.1
        obtain ⟨f1, x1, rcs1, v1, hlt, hfc1, hpc1, hph1, _, _, hcmd1, hrc1, hOth1⟩ :=
          wait_addr_to_start hP o haddr (isDec := false) (sp := next) (sz := next)
            (L := v + 1) (by omega) .hold (fun h => by cases h) (regs := s.regs) hfc
            (Or.inl ⟨by rw [hpc]; exact hpi, rfl⟩) (fun r hr _ => hRegs r hr)
            hcmdA hrcA hsum hremPos
        refine ⟨f1, x1, rcs1, v + 1, v1, Nat.le_of_lt hlt, hfc1, by rw [hpc1, hpc], by rw [hph1, hph],
          hrc1, ?_, hOth1⟩
        refine ⟨by omega, ?_, (fun _ _ _ _ _ heq => by rw [hrc1] at heq; cases heq),
          Or.inl ⟨hcmd1, fun n _ heq => by rw [hrc1] at heq; cases heq; omega⟩⟩
        rw [hrc1]; simp [RegCut.len, hcmd1, Command.offset]
    obtain ⟨f1, x1, rcs1, n1, v1, hle1, hfc1, hpc1, hph1, hrc1A, hA1, hOth1⟩ := hP1Start
    -- Phase 1b: switch `addr` in phase `.first` → enters `.second` with `justStarted = true`.
    have hFit1 : ∀ r < P.nRegs, match rcs1 r with | .start n _ => (x1.pair r).cmd.offset ≤ n + 1 | .mid _ _ _ _ _ => True := by
      intro r hr; by_cases hra : r = addr
      · subst hra; exact regHoldOk_fit hA1
      · exact regHoldOk_fit (hOth1 r hr hra)
    obtain ⟨rcs2, hfc2, htr1⟩ := frame_step hP o hfc1 hFit1
    set rep1 : ℕ → Bool → Bool := fun r side => (rcs1 r).isStart && (side == !(x1.pair r).sender)
    set x2 := QueueController.step P.prog P.entry x1 rep1
    have hsw1A : QueueController.switches x1 rep1 addr = true := by
      simp [QueueController.switches, rep1, hrc1A, RegCut.isStart]
    have hx2Meta : x2.pc = s.pc ∧ x2.phase = .second ∧ x2.justStarted = true ∧ (x2.pair addr).cmd = .hold := by
      dsimp only [x2, QueueController.step]
      rw [hfc1.1, hpc1, hpi]
      simp [QueueController.runAddressed, hsw1A, hph1, hpc1, QueueController.nextPair, QueueController.addressedCommand]
    have hOth2 : ∀ r < P.nRegs, r ≠ addr → RegHoldOk (x2.pair r) (rcs2 r) (s.regs r + 1) := by
      intro r hr hra
      refine regHoldOk_step (hOth1 r hr hra) ?_ ?_ (htr1 r hr)
      · intro hst
        have hswR : QueueController.switches x1 rep1 r = true := by simp [QueueController.switches, rep1, hst]
        dsimp only [x2, QueueController.step]; rw [hfc1.1, hpc1, hpi]
        simp [QueueController.runAddressed, hsw1A, hph1, QueueController.nextPair, hswR, hra]
      · intro hnst
        exact QueueController.step_keeps_nonswitch P.prog P.entry x1 rep1 r hfc1.1
          (by simp [QueueController.switches, rep1, hnst])
    have htr1A := htr1 addr haddr
    rw [hrc1A] at htr1A; dsimp only at htr1A
    have hm1 : n1 + 2 - (x1.pair addr).cmd.offset = v + 1 := by
      have := hA1.2.1; rw [hrc1A] at this; exact this
    rw [hm1] at htr1A
    -- Phase 2a: wait `v` frames to reach `.start (v + 1)` in phase `.second`.
    have hP2Start : ∃ (f2 : ℕ) (x2' : QueueController.State ℕ ℕ) (rcs2' : ℕ → RegCut) (v2' : List Service),
        f1 < f2 ∧ FrameCut P o f2 x2' rcs2' ∧ x2'.pc = s.pc ∧ x2'.phase = .second ∧
        (x2'.pair addr).cmd = .hold ∧ rcs2' addr = .start (v + 1) v2' ∧
        (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x2'.pair r) (rcs2' r) (s.regs r + 1)) := by
      by_cases hv0 : v = 0
      · rw [hv0, if_pos rfl] at htr1A
        exact ⟨f1 + 1, x2, rcs2, _, by omega, hfc2, hx2Meta.1, hx2Meta.2.1, hx2Meta.2.2.2,
          by rw [hv0]; exact htr1A, hOth2⟩
      · rw [if_neg (by omega)] at htr1A
        obtain ⟨b', dPrev', wf, hrc2A⟩ := htr1A
        obtain ⟨f2, x2', rcs2', v2', hlt2, hfc2', hpc2', hph2', _, _, hcmd2', hrc2', hOth2'⟩ :=
          wait_addr_to_start hP o haddr (isDec := false) (sp := next) (sz := next)
            (L := v + 1) (by omega) .hold (fun h => by cases h) (regs := s.regs) hfc2
            (Or.inl ⟨by rw [hx2Meta.1]; exact hpi, rfl⟩) hOth2 hx2Meta.2.2.2 hrc2A
            (by omega) (by omega)
        exact ⟨f2, x2', rcs2', v2', by omega, hfc2', by rw [hpc2', hx2Meta.1], by rw [hph2', hx2Meta.2.1],
          hcmd2', hrc2', hOth2'⟩
    obtain ⟨f2, x2', rcs2', v2', hlt2, hfc2', hpc2', hph2', hcmd2', hrc2'A, hOth2'⟩ := hP2Start
    -- Phase 2b: switch `addr` in phase `.second` → enters `.third` with `(x3.pair addr).cmd = .inc`.
    have hFit2 : ∀ r < P.nRegs, match rcs2' r with | .start n _ => (x2'.pair r).cmd.offset ≤ n + 1 | .mid _ _ _ _ _ => True := by
      intro r hr; by_cases hra : r = addr
      · subst hra; rw [hrc2'A, hcmd2']; simp [Command.offset]
      · exact regHoldOk_fit (hOth2' r hr hra)
    obtain ⟨rcs3, hfc3, htr2⟩ := frame_step hP o hfc2' hFit2
    set rep2 : ℕ → Bool → Bool := fun r side => (rcs2' r).isStart && (side == !(x2'.pair r).sender)
    set x3 := QueueController.step P.prog P.entry x2' rep2
    have hsw2A : QueueController.switches x2' rep2 addr = true := by
      simp [QueueController.switches, rep2, hrc2'A, RegCut.isStart]
    have hx3Meta : x3.pc = s.pc ∧ x3.phase = .third ∧ (x3.pair addr).cmd = .inc := by
      dsimp only [x3, QueueController.step]
      rw [hfc2'.1, hpc2', hpi]
      simp [QueueController.runAddressed, hsw2A, hph2', hpc2', QueueController.nextPair, QueueController.addressedCommand]
    have hOth3 : ∀ r < P.nRegs, r ≠ addr → RegHoldOk (x3.pair r) (rcs3 r) (s.regs r + 1) := by
      intro r hr hra
      refine regHoldOk_step (hOth2' r hr hra) ?_ ?_ (htr2 r hr)
      · intro hst
        have hswR : QueueController.switches x2' rep2 r = true := by simp [QueueController.switches, rep2, hst]
        dsimp only [x3, QueueController.step]; rw [hfc2'.1, hpc2', hpi]
        simp [QueueController.runAddressed, hsw2A, hph2', QueueController.nextPair, hswR, hra]
      · intro hnst
        exact QueueController.step_keeps_nonswitch P.prog P.entry x2' rep2 r hfc2'.1
          (by simp [QueueController.switches, rep2, hnst])
    have htr2A := htr2 addr haddr
    rw [hrc2'A, hcmd2'] at htr2A; simp only [Command.offset] at htr2A
    rw [show v + 1 + 2 - 2 = v + 1 by omega] at htr2A
    -- Phase 3a: wait `v` frames to reach `.start (v + 1)` in phase `.third`.
    have hP3Start : ∃ (f3 : ℕ) (x3' : QueueController.State ℕ ℕ) (rcs3' : ℕ → RegCut) (v3' : List Service),
        f2 < f3 ∧ FrameCut P o f3 x3' rcs3' ∧ x3'.pc = s.pc ∧ x3'.phase = .third ∧
        (x3'.pair addr).cmd = .inc ∧ rcs3' addr = .start (v + 1) v3' ∧
        (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x3'.pair r) (rcs3' r) (s.regs r + 1)) := by
      by_cases hv0 : v = 0
      · rw [hv0, if_pos rfl] at htr2A
        exact ⟨f2 + 1, x3, rcs3, _, by omega, hfc3, hx3Meta.1, hx3Meta.2.1, hx3Meta.2.2,
          by rw [hv0]; exact htr2A, hOth3⟩
      · rw [if_neg (by omega)] at htr2A
        obtain ⟨b', dPrev', wf, hrc3A⟩ := htr2A
        obtain ⟨f3, x3', rcs3', v3', hlt3, hfc3', hpc3', hph3', _, _, hcmd3', hrc3', hOth3'⟩ :=
          wait_addr_to_start hP o haddr (isDec := false) (sp := next) (sz := next)
            (L := v + 1) (by omega) .inc (fun h => by cases h) (regs := s.regs) hfc3
            (Or.inl ⟨by rw [hx3Meta.1]; exact hpi, rfl⟩) hOth3 hx3Meta.2.2 hrc3A
            (by omega) (by omega)
        exact ⟨f3, x3', rcs3', v3', by omega, hfc3', by rw [hpc3', hx3Meta.1], by rw [hph3', hx3Meta.2.1],
          hcmd3', hrc3', hOth3'⟩
    obtain ⟨f3, x3', rcs3', v3', hlt3, hfc3', hpc3', hph3', hcmd3', hrc3'A, hOth3'⟩ := hP3Start
    -- Phase 3b: switch `addr` in phase `.third` → `SyncFirst` at `regStep P s`!
    have hFit3 : ∀ r < P.nRegs, match rcs3' r with | .start n _ => (x3'.pair r).cmd.offset ≤ n + 1 | .mid _ _ _ _ _ => True := by
      intro r hr; by_cases hra : r = addr
      · subst hra; rw [hrc3'A, hcmd3']; simp [Command.offset]
      · exact regHoldOk_fit (hOth3' r hr hra)
    obtain ⟨rcs4, hfc4, htr3⟩ := frame_step hP o hfc3' hFit3
    set rep3 : ℕ → Bool → Bool := fun r side => (rcs3' r).isStart && (side == !(x3'.pair r).sender)
    set x4 := QueueController.step P.prog P.entry x3' rep3
    have hsw3A : QueueController.switches x3' rep3 addr = true := by
      simp [QueueController.switches, rep3, hrc3'A, RegCut.isStart]
    have hx4Meta : x4.pc = next ∧ x4.phase = .first ∧ x4.justStarted = false ∧ (x4.pair addr).cmd = .hold := by
      dsimp only [x4, QueueController.step]
      rw [hfc3'.1, hpc3', hpi]
      simp [QueueController.runAddressed, hsw3A, hph3', QueueController.nextPair, QueueController.addressedCommand]
    have htr3A := htr3 addr haddr
    rw [hrc3'A, hcmd3'] at htr3A; simp only [Command.offset] at htr3A
    rw [show v + 1 + 2 - 1 = v + 2 by omega, if_neg (by omega)] at htr3A
    obtain ⟨b4, dPrev4, wf4, hrc4A⟩ := htr3A
    refine ⟨f3 + 1, x4, rcs4, by omega, by omega, hfc4, ?_, hx4Meta.2.1, hx4Meta.2.2.1, fun r hr => ?_⟩
    · unfold regStep; rw [hpi]; exact hx4Meta.1
    · unfold regStep; rw [hpi]; dsimp only
      by_cases hra : r = addr
      · subst hra; rw [if_pos rfl, hrc4A]
        refine ⟨by omega, ?_, (fun _ _ _ _ _ heq => by cases heq; omega),
          Or.inl ⟨hx4Meta.2.2.2, fun _ _ heq => by cases heq⟩⟩
        simp [RegCut.len, v]; omega
      · rw [if_neg hra]
        refine regHoldOk_step (hOth3' r hr hra) ?_ ?_ (htr3 r hr)
        · intro hst
          have hswR : QueueController.switches x3' rep3 r = true := by simp [QueueController.switches, rep3, hst]
          dsimp only [x4, QueueController.step]; rw [hfc3'.1, hpc3', hpi]
          simp [QueueController.runAddressed, hsw3A, hph3', QueueController.nextPair, hswR, hra]
        · intro hnst
          exact QueueController.step_keeps_nonswitch P.prog P.entry x3' rep3 r hfc3'.1
            (by simp [QueueController.switches, rep3, hnst])
  | dec addr sp sz =>
    rw [hpi] at hprogWF
    have haddr : addr < P.nRegs := hprogWF.1
    set v := s.regs addr
    obtain ⟨hf1, hfc, hpc, hph, _, hRegs⟩ := hs
    -- Phase 1a: reach `.start` for `addr` in phase `.first`.
    have hP1Start : ∃ (f1 : ℕ) (x1 : QueueController.State ℕ ℕ) (rcs1 : ℕ → RegCut)
        (n1 : ℕ) (v1 : List Service),
        f ≤ f1 ∧ FrameCut P o f1 x1 rcs1 ∧ x1.pc = s.pc ∧ x1.phase = .first ∧
        rcs1 addr = .start n1 v1 ∧ RegHoldOk (x1.pair addr) (rcs1 addr) (v + 1) ∧
        (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x1.pair r) (rcs1 r) (s.regs r + 1)) := by
      cases hrcA : rcs addr with
      | start n0 v0 =>
        exact ⟨f, x, rcs, n0, v0, le_rfl, hfc, hpc, hph, hrcA, hRegs addr haddr,
          fun r hr _ => hRegs r hr⟩
      | mid b dPrev w done rem =>
        have hA := hRegs addr haddr
        have hcmdA : (x.pair addr).cmd = .hold := by
          rcases hA.2.2.2 with ⟨hc, _⟩ | ⟨_, heq⟩
          · exact hc
          · rw [hrcA] at heq; cases heq
        have hsum : done + rem = v + 1 := by
          have := hA.2.1; rw [hrcA] at this; exact this
        have hremPos : 1 ≤ rem := by
          have hm := hfc.2.2.2.1 addr haddr; rw [hrcA] at hm; exact hm.2.2.2.1
        obtain ⟨f1, x1, rcs1, v1, hlt, hfc1, hpc1, hph1, _, _, hcmd1, hrc1, hOth1⟩ :=
          wait_addr_to_start hP o haddr (isDec := true) (sp := sp) (sz := sz)
            (L := v + 1) (by omega) .hold (fun h => by cases h) (regs := s.regs) hfc
            (Or.inr ⟨by rw [hpc]; exact hpi, rfl⟩) (fun r hr _ => hRegs r hr)
            hcmdA hrcA hsum hremPos
        refine ⟨f1, x1, rcs1, v + 1, v1, Nat.le_of_lt hlt, hfc1, by rw [hpc1, hpc], by rw [hph1, hph],
          hrc1, ?_, hOth1⟩
        refine ⟨by omega, ?_, (fun _ _ _ _ _ heq => by rw [hrc1] at heq; cases heq),
          Or.inl ⟨hcmd1, fun n _ heq => by rw [hrc1] at heq; cases heq; omega⟩⟩
        rw [hrc1]; simp [RegCut.len, hcmd1, Command.offset]
    obtain ⟨f1, x1, rcs1, n1, v1, hle1, hfc1, hpc1, hph1, hrc1A, hA1, hOth1⟩ := hP1Start
    -- Phase 1b: switch `addr` in phase `.first` → enters `.second` with `justStarted = true`.
    have hFit1 : ∀ r < P.nRegs, match rcs1 r with | .start n _ => (x1.pair r).cmd.offset ≤ n + 1 | .mid _ _ _ _ _ => True := by
      intro r hr; by_cases hra : r = addr
      · subst hra; exact regHoldOk_fit hA1
      · exact regHoldOk_fit (hOth1 r hr hra)
    obtain ⟨rcs2, hfc2, htr1⟩ := frame_step hP o hfc1 hFit1
    set rep1 : ℕ → Bool → Bool := fun r side => (rcs1 r).isStart && (side == !(x1.pair r).sender)
    set x2 := QueueController.step P.prog P.entry x1 rep1
    have hsw1A : QueueController.switches x1 rep1 addr = true := by
      simp [QueueController.switches, rep1, hrc1A, RegCut.isStart]
    have hx2Meta : x2.pc = s.pc ∧ x2.phase = .second ∧ x2.justStarted = true ∧ (x2.pair addr).cmd = .hold := by
      dsimp only [x2, QueueController.step]
      rw [hfc1.1, hpc1, hpi]
      simp [QueueController.runAddressed, hsw1A, hph1, hpc1, QueueController.nextPair, QueueController.addressedCommand]
    have hOth2 : ∀ r < P.nRegs, r ≠ addr → RegHoldOk (x2.pair r) (rcs2 r) (s.regs r + 1) := by
      intro r hr hra
      refine regHoldOk_step (hOth1 r hr hra) ?_ ?_ (htr1 r hr)
      · intro hst
        have hswR : QueueController.switches x1 rep1 r = true := by simp [QueueController.switches, rep1, hst]
        dsimp only [x2, QueueController.step]; rw [hfc1.1, hpc1, hpi]
        simp [QueueController.runAddressed, hsw1A, hph1, QueueController.nextPair, hswR, hra]
      · intro hnst
        exact QueueController.step_keeps_nonswitch P.prog P.entry x1 rep1 r hfc1.1
          (by simp [QueueController.switches, rep1, hnst])
    have htr1A := htr1 addr haddr
    rw [hrc1A] at htr1A; dsimp only at htr1A
    have hm1 : n1 + 2 - (x1.pair addr).cmd.offset = v + 1 := by
      have := hA1.2.1; rw [hrc1A] at this; exact this
    rw [hm1] at htr1A
    -- Phase 2a: wait `v` frames → `x2'.justStarted = decide (v = 0)`!
    have hP2Start : ∃ (f2 : ℕ) (x2' : QueueController.State ℕ ℕ) (rcs2' : ℕ → RegCut) (v2' : List Service),
        f1 < f2 ∧ FrameCut P o f2 x2' rcs2' ∧ x2'.pc = s.pc ∧ x2'.phase = .second ∧
        x2'.justStarted = decide (v = 0) ∧
        (x2'.pair addr).cmd = .hold ∧ rcs2' addr = .start (v + 1) v2' ∧
        (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x2'.pair r) (rcs2' r) (s.regs r + 1)) := by
      by_cases hv0 : v = 0
      · rw [hv0, if_pos rfl] at htr1A
        exact ⟨f1 + 1, x2, rcs2, _, by omega, hfc2, hx2Meta.1, hx2Meta.2.1,
          by rw [hx2Meta.2.2.1, hv0]; rfl, hx2Meta.2.2.2, by rw [hv0]; exact htr1A, hOth2⟩
      · rw [if_neg (by omega)] at htr1A
        obtain ⟨b', dPrev', wf, hrc2A⟩ := htr1A
        obtain ⟨f2, x2', rcs2', v2', hlt2, hfc2', hpc2', hph2', _, hjs2', hcmd2', hrc2', hOth2'⟩ :=
          wait_addr_to_start hP o haddr (isDec := true) (sp := sp) (sz := sz)
            (L := v + 1) (by omega) .hold (fun h => by cases h) (regs := s.regs) hfc2
            (Or.inr ⟨by rw [hx2Meta.1]; exact hpi, rfl⟩) hOth2 hx2Meta.2.2.2 hrc2A
            (by omega) (by omega)
        exact ⟨f2, x2', rcs2', v2', by omega, hfc2', by rw [hpc2', hx2Meta.1], by rw [hph2', hx2Meta.2.1],
          by rw [hjs2', decide_eq_false hv0], hcmd2', hrc2', hOth2'⟩
    obtain ⟨f2, x2', rcs2', v2', hlt2, hfc2', hpc2', hph2', hjs2', hcmd2', hrc2'A, hOth2'⟩ := hP2Start
    -- Phase 2b: switch `addr` in phase `.second` → enters `.third` with `cmd = if v = 0 then .hold else .dec` and `tookZero = decide (v = 0)`.
    have hFit2 : ∀ r < P.nRegs, match rcs2' r with | .start n _ => (x2'.pair r).cmd.offset ≤ n + 1 | .mid _ _ _ _ _ => True := by
      intro r hr; by_cases hra : r = addr
      · subst hra; rw [hrc2'A, hcmd2']; simp [Command.offset]
      · exact regHoldOk_fit (hOth2' r hr hra)
    obtain ⟨rcs3, hfc3, htr2⟩ := frame_step hP o hfc2' hFit2
    set rep2 : ℕ → Bool → Bool := fun r side => (rcs2' r).isStart && (side == !(x2'.pair r).sender)
    set x3 := QueueController.step P.prog P.entry x2' rep2
    have hsw2A : QueueController.switches x2' rep2 addr = true := by
      simp [QueueController.switches, rep2, hrc2'A, RegCut.isStart]
    set newCmd : Command := if v = 0 then .hold else .dec
    have hx3Meta : x3.pc = s.pc ∧ x3.phase = .third ∧ x3.tookZero = decide (v = 0) ∧ (x3.pair addr).cmd = newCmd := by
      dsimp only [x3, QueueController.step]
      rw [hfc2'.1, hpc2', hpi]
      simp [QueueController.runAddressed, hsw2A, hph2', hpc2', hjs2', QueueController.nextPair,
        QueueController.addressedCommand, newCmd]
    have hOth3 : ∀ r < P.nRegs, r ≠ addr → RegHoldOk (x3.pair r) (rcs3 r) (s.regs r + 1) := by
      intro r hr hra
      refine regHoldOk_step (hOth2' r hr hra) ?_ ?_ (htr2 r hr)
      · intro hst
        have hswR : QueueController.switches x2' rep2 r = true := by simp [QueueController.switches, rep2, hst]
        dsimp only [x3, QueueController.step]; rw [hfc2'.1, hpc2', hpi]
        simp [QueueController.runAddressed, hsw2A, hph2', QueueController.nextPair, hswR, hra]
      · intro hnst
        exact QueueController.step_keeps_nonswitch P.prog P.entry x2' rep2 r hfc2'.1
          (by simp [QueueController.switches, rep2, hnst])
    have htr2A := htr2 addr haddr
    rw [hrc2'A, hcmd2'] at htr2A; simp only [Command.offset] at htr2A
    rw [show v + 1 + 2 - 2 = v + 1 by omega] at htr2A
    -- Phase 3a: wait `v` frames in phase `.third`.
    have hP3Start : ∃ (f3 : ℕ) (x3' : QueueController.State ℕ ℕ) (rcs3' : ℕ → RegCut) (v3' : List Service),
        f2 < f3 ∧ FrameCut P o f3 x3' rcs3' ∧ x3'.pc = s.pc ∧ x3'.phase = .third ∧
        x3'.tookZero = decide (v = 0) ∧ (x3'.pair addr).cmd = newCmd ∧
        rcs3' addr = .start (v + 1) v3' ∧
        (∀ r < P.nRegs, r ≠ addr → RegHoldOk (x3'.pair r) (rcs3' r) (s.regs r + 1)) := by
      by_cases hv0 : v = 0
      · rw [hv0, if_pos rfl] at htr2A
        exact ⟨f2 + 1, x3, rcs3, _, by omega, hfc3, hx3Meta.1, hx3Meta.2.1, hx3Meta.2.2.1,
          hx3Meta.2.2.2, by rw [hv0]; exact htr2A, hOth3⟩
      · rw [if_neg (by omega)] at htr2A
        obtain ⟨b', dPrev', wf, hrc3A⟩ := htr2A
        obtain ⟨f3, x3', rcs3', v3', hlt3, hfc3', hpc3', hph3', htz3', _, hcmd3', hrc3', hOth3'⟩ :=
          wait_addr_to_start hP o haddr (isDec := true) (sp := sp) (sz := sz)
            (L := v + 1) (by omega) newCmd (fun _ => by omega) (regs := s.regs) hfc3
            (Or.inr ⟨by rw [hx3Meta.1]; exact hpi, rfl⟩) hOth3 hx3Meta.2.2.2 hrc3A
            (by omega) (by omega)
        exact ⟨f3, x3', rcs3', v3', by omega, hfc3', by rw [hpc3', hx3Meta.1], by rw [hph3', hx3Meta.2.1],
          by rw [htz3', hx3Meta.2.2.1], hcmd3', hrc3', hOth3'⟩
    obtain ⟨f3, x3', rcs3', v3', hlt3, hfc3', hpc3', hph3', htz3', hcmd3', hrc3'A, hOth3'⟩ := hP3Start
    -- Phase 3b: switch `addr` in phase `.third` → `SyncFirst` at `regStep P s`!
    have hFit3 : ∀ r < P.nRegs, match rcs3' r with | .start n _ => (x3'.pair r).cmd.offset ≤ n + 1 | .mid _ _ _ _ _ => True := by
      intro r hr; by_cases hra : r = addr
      · subst hra; rw [hrc3'A, hcmd3']; dsimp only [newCmd]
        by_cases hv0 : v = 0
        · rw [if_pos hv0]; simp [Command.offset]
        · rw [if_neg hv0]; simp [Command.offset]; omega
      · exact regHoldOk_fit (hOth3' r hr hra)
    obtain ⟨rcs4, hfc4, htr3⟩ := frame_step hP o hfc3' hFit3
    set rep3 : ℕ → Bool → Bool := fun r side => (rcs3' r).isStart && (side == !(x3'.pair r).sender)
    set x4 := QueueController.step P.prog P.entry x3' rep3
    have hsw3A : QueueController.switches x3' rep3 addr = true := by
      simp [QueueController.switches, rep3, hrc3'A, RegCut.isStart]
    have hx4Meta : x4.pc = (if v = 0 then sz else sp) ∧ x4.phase = .first ∧
        x4.justStarted = false ∧ (x4.pair addr).cmd = .hold := by
      dsimp only [x4, QueueController.step]
      rw [hfc3'.1, hpc3', hpi]
      simp [QueueController.runAddressed, hsw3A, hph3', htz3', QueueController.nextPair, QueueController.addressedCommand]
    have htr3A := htr3 addr haddr
    rw [hrc3'A, hcmd3'] at htr3A; dsimp only [newCmd] at htr3A
    refine ⟨f3 + 1, x4, rcs4, by omega, by omega, hfc4, ?_, hx4Meta.2.1, hx4Meta.2.2.1, fun r hr => ?_⟩
    · unfold regStep; rw [hpi]; dsimp only
      by_cases hv0 : s.regs addr = 0
      · have hv0' : v = 0 := hv0
        rw [if_pos hv0, hx4Meta.1, if_pos hv0']
      · have hv0' : v ≠ 0 := hv0
        rw [if_neg hv0, hx4Meta.1, if_neg hv0']
    · unfold regStep; rw [hpi]; dsimp only
      by_cases hra : r = addr
      · subst hra
        by_cases hv0 : s.regs r = 0
        · have hv0' : v = 0 := hv0
          rw [if_pos hv0]; dsimp only
          rw [if_pos hv0', hv0'] at htr3A
          simp only [Command.offset, Nat.zero_add, show 1 + 2 - 2 = 1 by omega, ↓reduceIte] at htr3A
          rw [htr3A]
          refine ⟨by omega, ?_, (fun _ _ _ _ _ heq => by cases heq),
            Or.inl ⟨hx4Meta.2.2.2, fun _ _ heq => by cases heq; omega⟩⟩
          simp [RegCut.len, hx4Meta.2.2.2, Command.offset, hv0]
        · have hv0' : v ≠ 0 := hv0
          rw [if_neg hv0]; dsimp only; rw [if_pos rfl]
          rw [if_neg hv0'] at htr3A
          simp only [Command.offset, show v + 1 + 2 - 3 = v by omega] at htr3A
          by_cases hv1 : v = 1
          · rw [if_pos hv1] at htr3A; rw [htr3A]
            refine ⟨by omega, ?_, (fun _ _ _ _ _ heq => by cases heq),
              Or.inl ⟨hx4Meta.2.2.2, fun _ _ heq => by cases heq; omega⟩⟩
            simp [RegCut.len, hx4Meta.2.2.2, Command.offset, v, hv1]
          · rw [if_neg hv1] at htr3A
            obtain ⟨b4, dPrev4, wf4, hrc4A⟩ := htr3A
            rw [hrc4A]
            refine ⟨by omega, ?_, (fun _ _ _ _ _ heq => by cases heq; omega),
              Or.inl ⟨hx4Meta.2.2.2, fun _ _ heq => by cases heq⟩⟩
            simp [RegCut.len, v]; omega
      · have hregEq : (if s.regs addr = 0 then ⟨sz, s.regs⟩ else ⟨sp, fun r' => if r' = addr then s.regs r' - 1 else s.regs r'⟩ : RegState).regs r =
            s.regs r := by
          by_cases hv0 : s.regs addr = 0 <;> simp [hv0, hra]
        rw [hregEq]
        refine regHoldOk_step (hOth3' r hr hra) ?_ ?_ (htr3 r hr)
        · intro hst
          have hswR : QueueController.switches x3' rep3 r = true := by simp [QueueController.switches, rep3, hst]
          dsimp only [x4, QueueController.step]; rw [hfc3'.1, hpc3', hpi]
          simp [QueueController.runAddressed, hsw3A, hph3', QueueController.nextPair, hswR, hra]
        · intro hnst
          exact QueueController.step_keeps_nonswitch P.prog P.entry x3' rep3 r hfc3'.1
            (by simp [QueueController.switches, rep3, hnst])

theorem syncFirst_run {P : FinProg} (hP : P.WF) (o : EventOrder) (k : ℕ) :
    ∃ (f : ℕ) (x : QueueController.State ℕ ℕ) (rcs : ℕ → RegCut),
      SyncFirst P o f x rcs (regRun P k) := by
  induction k with
  | zero => exact ⟨1, QueueController.initial P.entry, fun _ => RegCut.start 0 [], syncFirst_init hP o⟩
  | succ k ih =>
    obtain ⟨f, x, rcs, hs⟩ := ih
    obtain ⟨f', x', rcs', _, hs'⟩ := syncFirst_step hP o hs (regRun_pc_lt hP k)
    refine ⟨f', x', rcs', ?_⟩
    rw [regRun, Function.iterate_succ_apply']; exact hs'

/-! ### Main bidirectional soundness & completeness theorems for `compiledNetwork P` -/

private theorem foldl_max_ge (l : List ℕ) (acc x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have hacc : ∀ (m : List ℕ) (v : ℕ), v ≤ m.foldl max v := by
      intro m; induction m with
      | nil => intro v; exact le_rfl
      | cons b t ihm =>
        intro v; simp only [List.foldl_cons]
        exact (le_max_left v b).trans (ihm (max v b))
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (le_max_right acc x).trans (hacc tl (max acc x))
    · exact ih (max acc a) htl

/-- If `P` halts, then `compiledNetwork P` is bounded under both simultaneous-event rules. -/
theorem compiled_bounded_of_halts {P : FinProg} (hP : P.WF) (hh : regHalts P) (o : EventOrder) :
    Challenge.bounded (compiledNetwork P) o := by
  obtain ⟨hC, _⟩ := compiledCircuit_wf hP
  obtain ⟨kHalt, hHalt⟩ := hh
  obtain ⟨fHalt, xHalt, rcsHalt, hsHalt⟩ := syncFirst_run hP o kHalt
  dsimp only [compiledNetwork]
  set C := compiledCircuit P
  set N := compileNetwork C
  set e := netE C
  have he : 1000 ≤ e := netE_ge C
  let Bregs : ℕ := ((List.range P.nRegs).map (regRun P kHalt).regs).foldl max 0
  let Bpre : ℕ := (fHalt * (900 * e)) * (N.stations.length + N.2.2.length)
  let B : ℕ := max Bpre (max 5 (Bregs + 5))
  apply bounded_of_frame_cut_bound (compileNetwork_admissible hC) o (900 * e) B (by omega)
  intro f s hs
  by_cases hlt : f < fHalt
  · have hq := qPop_project_le_population (compileNetwork C) s
      ((Challenge.step (compileNetwork C) o)^[f * (900 * e)] Challenge.empty)
    have hpop := iterate_step_population_le (compileNetwork C) o Challenge.empty (f * (900 * e))
    have h0 : Challenge.empty.population = 0 := rfl
    have hmul : f * (900 * e) ≤ fHalt * (900 * e) := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have hmul2 : f * (900 * e) * ((compileNetwork C).stations.length + (compileNetwork C).2.2.length) ≤ Bpre :=
      Nat.mul_le_mul_right _ hmul
    omega
  · obtain ⟨x', rcs', hs'⟩ := syncFirst_halt_forever hP o hsHalt hHalt (f - fHalt)
    have hfEq : fHalt + (f - fHalt) = f := by omega
    rw [hfEq] at hs'
    have hB' := frameCut_qPop_le hP hs'.2.1 (Bregs + 1) (fun r hr => by
      have hlen := (hs'.2.2.2.2.2 r hr).2.1
      have hmem : (regRun P kHalt).regs r ∈ (List.range P.nRegs).map (regRun P kHalt).regs :=
        List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
      have hle := foldl_max_ge _ 0 _ hmem
      omega) s hs
    change qPop (project (compileNetwork C) s
        (((Challenge.step (compileNetwork C) o)^[f * (900 * e)] Challenge.empty).waiting,
         ((Challenge.step (compileNetwork C) o)^[f * (900 * e)] Challenge.empty).serving)) ≤ max 5 (Bregs + 1 + 4) at hB'
    omega

private theorem dataJobs_length_eq_counts' {H L : Job} (hne : H ≠ L) {w : List Job}
    (hD : DataJobs H L w) : w.length = w.count H + w.count L := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    have ha := hD a List.mem_cons_self
    have htl : DataJobs H L tl := fun x hx => hD x (List.mem_cons_of_mem _ hx)
    have hrec := ih htl
    rcases ha with rfl | rfl
    · simp [hne, hrec]; omega
    · simp [hne.symm, hrec]; omega

/-- If some register of `P` grows arbitrarily large, `compiledNetwork P` is unbounded
under both simultaneous-event rules. -/
theorem compiled_unbounded_of_unbounded_reg {P : FinProg} (hP : P.WF)
    (hunb : ∀ M : ℕ, ∃ k r : ℕ, r < P.nRegs ∧ M < (regRun P k).regs r) (o : EventOrder) :
    ¬ Challenge.bounded (compiledNetwork P) o := by
  dsimp only [compiledNetwork]
  set C := compiledCircuit P
  set N := compileNetwork C
  set e := netE C
  have he : 1000 ≤ e := netE_ge C
  apply not_bounded_of_unbounded_station (N := N) o
  intro M
  obtain ⟨k, r, hr, hgt⟩ := hunb (2 * M + 2)
  obtain ⟨f, x, rcs, hf1, hfc, _, _, _, hRegs⟩ := syncFirst_run hP o k
  have hReg := hRegs r hr
  have hm := hfc.2.2.2.1 r hr
  set kOld := 2 * r + if (x.pair r).sender then 1 else 0
  set kNew := otherSide kOld
  have hkPos : 0 < f * (900 * e) := Nat.mul_pos (by omega) (by omega)
  cases hrc : rcs r with
  | start n v0 =>
    have hge := frameCut_start_qPop_ge hfc hr hrc
    change n ≤ qPop (project N (stMain C kNew)
        (((Challenge.step N o)^[f * (900 * e)] Challenge.empty).waiting,
         ((Challenge.step N o)^[f * (900 * e)] Challenge.empty).serving)) at hge
    have hlen := hReg.2.1; rw [hrc] at hlen; dsimp only [RegCut.len] at hlen
    have hoff : (x.pair r).cmd.offset ≤ 2 := by
      rcases hReg.2.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> simp [Command.offset]
    exact ⟨f * (900 * e), stMain C kNew, hkPos, by omega⟩
  | mid b dPrev w done rem =>
    rw [hrc] at hm hReg
    dsimp only [RegCut.Matches, RegCut.len] at hm hReg
    rcases hm with ⟨_, _, _, _, hwD, _, hSum, hDone, hOld, hNew⟩
    have hRegLen : done + rem = (regRun P k).regs r + 1 := hReg.2.1
    have hneHL : [clsH C kNew] ≠ [clsL C kNew, clsDetC C kNew, clsH C kOld] := by simp
    have hwLen := dataJobs_length_eq_counts' hneHL hwD
    have hSum' : b + w.count [clsH C kNew] = rem := hSum
    have hDone' : w.count [clsL C kNew, clsDetC C kNew, clsH C kOld] = done := hDone
    have hPopOld : qPop (project N (stMain C kOld)
        (((Challenge.step N o)^[f * (900 * e)] Challenge.empty).waiting,
         ((Challenge.step N o)^[f * (900 * e)] Challenge.empty).serving)) = b + 1 := by
      rw [hOld]; simp [qPop]
    have hPopNew : qPop (project N (stMain C kNew)
        (((Challenge.step N o)^[f * (900 * e)] Challenge.empty).waiting,
         ((Challenge.step N o)^[f * (900 * e)] Challenge.empty).serving)) = w.length + 1 := by
      rw [hNew]; simp [qPop]
    by_cases hb : M < b + 1
    · exact ⟨f * (900 * e), stMain C kOld, hkPos, by omega⟩
    · exact ⟨f * (900 * e), stMain C kNew, hkPos, by omega⟩

#print axioms compiled_bounded_of_halts
#print axioms compiled_unbounded_of_unbounded_reg

end QueueCircuit
