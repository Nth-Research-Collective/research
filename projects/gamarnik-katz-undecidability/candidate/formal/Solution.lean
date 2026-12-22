import HardnessSource
import NetworkSim
import RegisterCompiler
import CompilePrimrec

/-! End-to-end proof of `Challenge.frozen` (both r.e. membership and r.e.-hardness
under both simultaneous-event orders `arrivalsFirst` and `oldWaitersFirst`). -/

namespace Solution

open Challenge QueueCircuit QueueHardness QueueController
open Nat.Partrec (Code)

private theorem codeStep_eq_regRun (P : FinProg) (he : P.entry = 0) (k : ℕ) :
    ((codeStep P.code)^[k] (0, fun _ => 0)).1 = (regRun P k).pc ∧
    ((codeStep P.code)^[k] (0, fun _ => 0)).2 = (regRun P k).regs := by
  induction k with
  | zero => exact ⟨he.symm, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', regRun, Function.iterate_succ_apply']
    rcases ih with ⟨hpc, hregs⟩
    set st := (codeStep P.code)^[k] (0, fun _ => 0)
    change (codeStep P.code st).1 = (regStep P (regRun P k)).pc ∧
      (codeStep P.code st).2 = (regStep P (regRun P k)).regs
    unfold codeStep regStep FinProg.prog
    rw [hpc, hregs]
    cases P.code[(regRun P k).pc]?.getD .halt with
    | halt => exact ⟨hpc, hregs⟩
    | inc addr next =>
      exact ⟨rfl, by funext r; by_cases hr : r = addr <;> simp [upd, hr]⟩
    | dec addr sp sz =>
      by_cases h0 : (regRun P k).regs addr = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact ⟨trivial, by funext r; by_cases hr : r = addr <;> simp [upd, hr]⟩

/-- Effective compiler from a partial-recursive code `c` and input `n` to an
admissible `Challenge.Network`. -/
noncomputable def compile (c : Code) (n : ℕ) : Challenge.Network :=
  compiledNetwork (compileProg c n)

theorem compile_admissible (c : Code) (n : ℕ) :
    (compile c n).admissible = true :=
  compileNetwork_admissible (compiledCircuit_wf (compileProg_wf c n)).1

theorem compile_halts_iff_bounded (c : Code) (n : ℕ) (order : EventOrder) :
    Halts c n ↔ bounded (compile c n) order := by
  have hP := compileProg_wf c n
  have he : (compileProg c n).entry = 0 := rfl
  constructor
  · intro hh
    obtain ⟨t, ht⟩ := compileProg_halts_of_halts c n hh
    have hreg : regHalts (compileProg c n) := by
      refine ⟨t, ?_⟩
      rw [← (codeStep_eq_regRun (compileProg c n) he t).1]
      exact ht
    exact compiled_bounded_of_halts hP hreg order
  · intro hb
    by_contra hnh
    have hunb : ∀ M : ℕ, ∃ k r : ℕ, r < (compileProg c n).nRegs ∧
        M < (regRun (compileProg c n) k).regs r := by
      intro M
      obtain ⟨t, r, hr, hlt⟩ := compileProg_unbounded_of_not_halts c n hnh M
      refine ⟨t, r, hr, ?_⟩
      rw [← (codeStep_eq_regRun (compileProg c n) he t).2]
      exact hlt
    exact compiled_unbounded_of_unbounded_reg hP hunb order hb

/-- Complete proof of `Challenge.frozen` under both simultaneous-event rules. -/
theorem answer : Challenge.frozen :=
  frozen_of_compiler compile compile_computable
    (fun c n => ⟨compile_admissible c n, compile_halts_iff_bounded c n⟩)

#print axioms answer

end Solution
