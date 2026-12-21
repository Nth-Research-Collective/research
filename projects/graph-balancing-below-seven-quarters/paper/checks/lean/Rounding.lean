import Matcher
import SlotHall

open Challenge

namespace GraphBalancing

variable {m n : ℕ}

def allSlots (m n : ℕ) : List (Slot m n) :=
  (List.finRange m).flatMap fun v => (List.finRange n).map fun k => (v, k)

theorem mem_allSlots (a : Slot m n) : a ∈ allSlots m n := by
  rcases a with ⟨v, k⟩
  exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩

def matchSlots (g : Instance m n) (x : Fraction n) : Option (SlotMatcher.Partial (Fin n) (Slot m n)) :=
  SlotMatcher.matchJobs (allowed g x) (allSlots m n) n (List.finRange n) (fun _ => none)

theorem matchSlots_correct {g : Instance m n} {T : ℚ} {x : Fraction n} (hf : feasible g T x) :
    ∃ p, matchSlots g x = some p ∧ SlotMatcher.Valid (allowed g x) Finset.univ p := by
  have hbase : SlotMatcher.Valid (allowed g x) ∅ (fun _ => none) := by
    constructor <;> simp
  have hd : ∀ j ∈ List.finRange n, j ∉ (∅ : Finset (Fin n)) := by simp
  have hfuel : (∅ : Finset (Fin n)).card + (List.finRange n).length ≤ n := by simp
  have he : (List.finRange n).toFinset ∪ (∅ : Finset (Fin n)) = Finset.univ := by
    ext i
    simp
  simpa only [he, matchSlots] using
    SlotMatcher.matchJobs_correct mem_allSlots (hall_slots hf) (List.nodup_finRange n) hd hbase hfuel

def getSlot (p : SlotMatcher.Partial (Fin n) (Slot m n)) (i : Fin n) : Option (Slot m n) :=
  (allSlots m n).findSome? fun a => if p a = some i then some a else none

theorem getSlot_eq {g : Instance m n} {x : Fraction n}
    {p : SlotMatcher.Partial (Fin n) (Slot m n)}
    (hp : SlotMatcher.Valid (allowed g x) Finset.univ p) {i : Fin n} {a : Slot m n}
    (ha : p a = some i) : getSlot p i = some a := by
  cases h : getSlot p i with
  | none =>
    have he := List.findSome?_eq_none_iff.mp h a (mem_allSlots a)
    simp [ha] at he
  | some b =>
    obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc
    · rename_i hd
      exact congrArg some ((Option.some.inj hc).symm.trans (hp.unique c a i hd ha))
    · contradiction

def scheduleFrom (g : Instance m n) (p : SlotMatcher.Partial (Fin n) (Slot m n)) : Schedule n :=
  fun i => match getSlot p i with
  | none => false
  | some a => decide (g.endpoint i false ≠ a.1)

theorem endpoint_scheduleFrom {g : Instance m n} {x : Fraction n}
    {p : SlotMatcher.Partial (Fin n) (Slot m n)}
    (hp : SlotMatcher.Valid (allowed g x) Finset.univ p) {i : Fin n} {a : Slot m n}
    (ha : p a = some i) : g.endpoint i (scheduleFrom g p i) = a.1 := by
  have hy := (mem_allowed.mp (hp.allowed a i ha)).1
  rcases (incident_of_length_pos hy : incident g a.1 i) with h | h
  · simp [scheduleFrom, getSlot_eq hp ha, h]
  · by_cases h' : g.endpoint i false = a.1
    · simp [scheduleFrom, getSlot_eq hp ha, h']
    · simp [scheduleFrom, getSlot_eq hp ha, h', h]

/-- The syntactic rounder is total. The default for a failed match lies
outside its feasible input domain, by `matchSlots_correct`. -/
def round : Rounder := fun g T x =>
  if 0 < T then ((matchSlots (normalize g T) x).map (scheduleFrom g)).getD (fun _ => false)
  else fun _ => false

theorem round_match {g : Instance m n} {T : ℚ} {x : Fraction n} (hf : feasible g T x) (hT : 0 < T) :
    ∃ p, matchSlots (normalize g T) x = some p ∧
      SlotMatcher.Valid (allowed (normalize g T) x) Finset.univ p ∧ round g T x = scheduleFrom g p := by
  obtain ⟨p, h, hp⟩ := matchSlots_correct (feasible_normalize hT hf)
  exact ⟨p, h, hp, by simp [round, hT, h]⟩

#print axioms matchSlots_correct
#print axioms endpoint_scheduleFrom
#print axioms round_match

end GraphBalancing
