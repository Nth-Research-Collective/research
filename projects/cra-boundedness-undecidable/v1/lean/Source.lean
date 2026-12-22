import Challenge
import Mathlib.Computability.Primrec.List

namespace HaltingSource

open Encodable Denumerable
open Nat.Partrec (Code)

/-- The fixed interpreter returns zero when its bounded evaluation succeeds. -/
def checkTime (e t : ℕ) : ℕ :=
  bif (Code.evaln t (ofNat Code e) 0).isSome then 0 else 1

theorem prim_checkTime : Primrec₂ checkTime := by
  have h : Primrec (fun p : ℕ × ℕ => Code.evaln p.2 (ofNat Code p.1) 0) :=
    Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0))
  exact (Primrec.option_isSome.comp h).cond (Primrec.const 0) (Primrec.const 1)

theorem compiler_input :
    @Nat.Primrec' 2 (fun v => checkTime v.head v.tail.head) :=
  Nat.Primrec'.prim_iff₂.mpr prim_checkTime

theorem checkTime_spec (e : Code) : (e.eval 0).Dom ↔ ∃ t, checkTime (encode e) t = 0 := by
  simp only [checkTime, ofNat_encode]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t, ht⟩ := Code.evaln_complete.mp hx
    exact ⟨t, by simp [show Code.evaln t e 0 = some x from ht]⟩
  · rintro ⟨t, ht⟩
    cases h : Code.evaln t e 0 with
    | none => simp [h] at ht
    | some x => exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_complete.mpr ⟨t, h⟩⟩

theorem time_controls : checkTime (encode Code.zero) 0 = 1 ∧
    checkTime (encode Code.zero) 1 = 0 := by
  simp [checkTime, ofNat_encode, Code.evaln]

/-- The reduction certificate alone suffices for the second half of the freeze. -/
theorem close_frozen (compile : Code → Challenge.Code 12)
    (hc : Computable compile)
    (hs : ∀ e, Challenge.Admissible (compile e) ∧
      (Challenge.Bounded (compile e) ↔ ¬(e.eval 0).Dom)) : Challenge.frozen := by
  refine ⟨⟨compile, hc, hs⟩, ?_⟩
  rintro ⟨test, ht, hsTest⟩
  have hn : ComputablePred (fun e : Code => ¬(e.eval 0).Dom) := by
    apply ComputablePred.computable_iff.mpr
    refine ⟨fun e => test (compile e), ht.comp hc, funext (fun e => propext ?_)⟩
    exact ((hsTest (compile e) (hs e).1).trans (hs e).2).symm
  exact ComputablePred.halting_problem 0 (by simpa only [not_not] using hn.not)

end HaltingSource

#print axioms HaltingSource.compiler_input
#print axioms HaltingSource.checkTime_spec
#print axioms HaltingSource.time_controls
#print axioms HaltingSource.close_frozen
