import Computability
import Mathlib.Computability.PartrecCode

namespace QueueHardness

open Challenge
open Nat.Partrec (Code)

def Halts (c : Code) (n : ℕ) : Prop := (Code.eval c n).Dom

theorem re_has_code (p : ℕ → Prop) (hp : REPred p) :
    ∃ c : Code, ∀ n, p n ↔ Halts c n := by
  let f : ℕ →. Unit := fun n => Part.assert (p n) fun _ => Part.some ()
  have hf : Partrec f := hp
  have hg : Partrec (fun n => (f n).map (fun _ => (0 : ℕ))) :=
    hf.map (Computable.const 0).to₂
  have hnat : Nat.Partrec (fun n => (f n).map (fun _ => (0 : ℕ))) :=
    Partrec.nat_iff.mp hg
  obtain ⟨c, hc⟩ := Code.exists_code.mp hnat
  refine ⟨c, fun n => ?_⟩
  have he := congrFun hc n
  rw [Halts, he]
  simp [f, Part.assert]

def acceptsWithin (c : Code) (n k : ℕ) : Bool := (Code.evaln k c n).isSome

theorem acceptsWithin_primrec (c : Code) : Primrec₂ (acceptsWithin c) := by
  exact (Primrec.option_isSome.comp
    (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))).to₂

theorem halts_iff_acceptsWithin (c : Code) (n : ℕ) :
    Halts c n ↔ ∃ k, acceptsWithin c n k = true := by
  rw [Halts, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
    refine ⟨k, ?_⟩
    simp [acceptsWithin, Option.mem_def.mp hk]
  · rintro ⟨k, hk⟩
    cases h : Code.evaln k c n with
    | none => simp [acceptsWithin, h] at hk
    | some y => exact ⟨y, Code.evaln_sound (k := k) (by simp [h])⟩

/-- The only hypothesis is the effective source-to-network compiler and
    its exact two-order correctness statement. -/
theorem frozen_of_compiler (compile : Code → ℕ → Network)
    (hc : ∀ c, Computable (compile c))
    (hs : ∀ c n, (compile c n).admissible = true ∧
      ∀ order, Halts c n ↔ bounded (compile c n) order) : Challenge.frozen := by
  refine ⟨QueueComputability.first_conjunct, ?_⟩
  intro p hp
  obtain ⟨c, he⟩ := re_has_code p hp
  exact ⟨compile c, hc c, fun n => ⟨(hs c n).1, fun order => (he n).trans ((hs c n).2 order)⟩⟩

#print axioms re_has_code
#print axioms halts_iff_acceptsWithin
#print axioms frozen_of_compiler

end QueueHardness
