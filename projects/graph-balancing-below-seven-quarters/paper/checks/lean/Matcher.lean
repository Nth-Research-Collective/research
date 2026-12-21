import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace SlotMatcher

variable {J S : Type} [DecidableEq J] [DecidableEq S]

abbrev Partial (J S : Type) := S → Option J
abbrev Row (J S : Type) := J × Partial J S

def put (p : Partial J S) (a : S) (i : J) : Partial J S :=
  fun b => if b = a then some i else p b

def choose (E : J → Finset S) (slots : List S) (rows : List (Row J S)) (T : Finset S) :
    Option (Row J S × S) :=
  rows.findSome? fun r => slots.findSome? fun a =>
    if a ∈ E r.1 ∧ a ∉ T then some (r, a) else none

/-- Search outside the reached slots. Each row stores the matching to use
if its job can move to a new slot. -/
def extend (E : J → Finset S) (slots : List S) (base : Partial J S) :
    Nat → List (Row J S) → Finset S → Option (Partial J S)
  | 0, _, _ => none
  | fuel + 1, rows, T =>
    match choose E slots rows T with
    | none => none
    | some (r, a) =>
      let next := put r.2 a r.1
      match base a with
      | none => some next
      | some j => extend E slots base fuel ((j, next) :: rows) (insert a T)

def augment (E : J → Finset S) (slots : List S) (base : Partial J S) (i : J)
    (fuel : Nat) : Option (Partial J S) := extend E slots base fuel [(i, base)] ∅

def matchJobs (E : J → Finset S) (slots : List S) (fuel : Nat) :
    List J → Partial J S → Option (Partial J S)
  | [], p => some p
  | i :: rest, p => (augment E slots p i fuel).bind (matchJobs E slots fuel rest)

section Proofs

variable {E : J → Finset S} {A : Finset J} {p : Partial J S}

/-- The map places exactly the jobs in `A`, each once, in allowed slots. -/
structure Valid (E : J → Finset S) (A : Finset J) (p : Partial J S) : Prop where
  jobs : ∀ j, j ∈ A ↔ ∃ a, p a = some j
  unique : ∀ a b j, p a = some j → p b = some j → a = b
  allowed : ∀ a j, p a = some j → a ∈ E j

theorem put_ok (hp : Valid E A p) {a : S} {i : J} (hi : i ∉ A) (ha : a ∈ E i) :
    Valid E (insert i (A.filter fun j => p a ≠ some j)) (put p a i) := by
  have two {b : S} {j : J} (hb : b ≠ a) (h : p b = some j) : p a ≠ some j :=
    fun h' => hb (hp.unique b a j h h')
  constructor
  · intro j
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hj, hd⟩)
      · exact ⟨a, by simp [put]⟩
      · obtain ⟨b, hb⟩ := (hp.jobs j).1 hj
        have hba : b ≠ a := fun hab => hd (hab ▸ hb)
        exact ⟨b, by simpa [put, hba] using hb⟩
    · rintro ⟨b, hb⟩
      by_cases h : b = a
      · exact Or.inl (by simpa [put, h] using hb.symm)
      · have hv : p b = some j := by simpa [put, h] using hb
        exact Or.inr ⟨(hp.jobs j).2 ⟨b, hv⟩, two h hv⟩
  · intro b c j hb hc
    by_cases hba : b = a <;> by_cases hca : c = a
    · exact hba.trans hca.symm
    · have hj : i = j := by simpa [put, hba] using hb
      have h : p c = some i := by simpa [put, hca, hj] using hc
      exact False.elim (hi ((hp.jobs i).2 ⟨c, h⟩))
    · have hj : i = j := by simpa [put, hca] using hc
      have h : p b = some i := by simpa [put, hba, hj] using hb
      exact False.elim (hi ((hp.jobs i).2 ⟨b, h⟩))
    · apply hp.unique b c j <;> simp_all [put]
  · intro b j hb
    by_cases h : b = a
    · have hj : i = j := by simpa [put, h] using hb
      exact h.symm ▸ (hj ▸ ha)
    · exact hp.allowed b j (by simpa [put, h] using hb)

def reached (rows : List (Row J S)) : Finset J := (rows.map Prod.fst).toFinset

omit [DecidableEq J] in
private theorem choose_some {slots : List S} {rows : List (Row J S)} {T : Finset S}
    {r : Row J S} {a : S} (h : choose E slots rows T = some (r, a)) :
    r ∈ rows ∧ a ∈ E r.1 ∧ a ∉ T := by
  obtain ⟨r', hr', hh⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b, _, hb⟩ := List.exists_of_findSome?_eq_some hh
  split at hb
  · rename_i hc
    cases hb
    exact ⟨hr', hc.1, hc.2⟩
  · contradiction

private theorem choose_none {slots : List S} {rows : List (Row J S)} {T : Finset S}
    (h : choose E slots rows T = none) (hs : ∀ a, a ∈ slots) :
    (reached rows).biUnion E ⊆ T := by
  intro a ha
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp ha
  simp only [reached, List.mem_toFinset, List.mem_map] at hi
  obtain ⟨r, hr, rfl⟩ := hi
  have hh := List.findSome?_eq_none_iff.mp h r hr
  have hh' := List.findSome?_eq_none_iff.mp hh a (hs a)
  by_contra ht
  simp [he, ht] at hh'

structure SearchInv (E : J → Finset S) (base : Partial J S) (W : Finset J)
    (rows : List (Row J S)) (T : Finset S) : Prop where
  subset : reached rows ⊆ W
  card : (reached rows).card = T.card + 1
  owner : ∀ a j, base a = some j → (j ∈ reached rows ↔ a ∈ T)
  valid : ∀ r ∈ rows, Valid E (W.erase r.1) r.2
  agree : ∀ r ∈ rows, ∀ a ∉ T, r.2 a = base a

omit [DecidableEq S] in
private theorem reached_cons (r : Row J S) (rows : List (Row J S)) :
    reached (r :: rows) = insert r.1 (reached rows) := by simp [reached]

private theorem choose_progress {rows : List (Row J S)} {T : Finset S} {W : Finset J}
    {slots : List S} (h : SearchInv E p W rows T) (hs : ∀ a, a ∈ slots)
    (hall : ∀ U : Finset J, U.card ≤ (U.biUnion E).card) :
    ∃ z, choose E slots rows T = some z := by
  cases hc : choose E slots rows T with
  | some z => exact ⟨z, rfl⟩
  | none =>
    have hn := Finset.card_le_card (choose_none hc hs)
    have h' := (hall (reached rows)).trans hn
    have hh := h.card
    omega

private theorem grow_valid {rows : List (Row J S)} {T : Finset S} {W : Finset J}
    (h : SearchInv E p W rows T) {r : Row J S} (hr : r ∈ rows) {a : S}
    (ha : a ∈ E r.1) (ht : a ∉ T) :
    Valid E (insert r.1 ((W.erase r.1).filter fun j => p a ≠ some j)) (put r.2 a r.1) := by
  simpa only [h.agree r hr a ht] using
    put_ok (h.valid r hr) (Finset.notMem_erase _ _) ha

private theorem grow_free {rows : List (Row J S)} {T : Finset S} {W : Finset J}
    (h : SearchInv E p W rows T) {r : Row J S} (hr : r ∈ rows) {a : S}
    (ha : a ∈ E r.1) (ht : a ∉ T) (hf : p a = none) :
    Valid E W (put r.2 a r.1) := by
  have hi : r.1 ∈ W := h.subset (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩))
  simpa [hf, Finset.insert_erase hi] using grow_valid h hr ha ht

private theorem grow_occupied {rows : List (Row J S)} {T : Finset S} {W : Finset J}
    (h : SearchInv E p W rows T) {r : Row J S} (hr : r ∈ rows) {a : S}
    (ha : a ∈ E r.1) (ht : a ∉ T) {j : J} (hj : p a = some j)
    (hjW : j ∈ W) (hu : ∀ b c i, p b = some i → p c = some i → b = c) :
    SearchInv E p W ((j, put r.2 a r.1) :: rows) (insert a T) := by
  have hiR : r.1 ∈ reached rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hiW := h.subset hiR
  have hjR : j ∉ reached rows := fun h' => ht ((h.owner a j hj).mp h')
  have hne : r.1 ≠ j := fun he => hjR (he ▸ hiR)
  constructor
  · rw [reached_cons]
    exact Finset.insert_subset hjW h.subset
  · rw [reached_cons, Finset.card_insert_of_notMem hjR, Finset.card_insert_of_notMem ht, h.card]
  · intro b i hb
    simp only [reached_cons, Finset.mem_insert, h.owner b i hb]
    exact or_congr (⟨fun he => hu b a i hb (he ▸ hj), fun he => by simpa [he, hj] using hb.symm⟩) Iff.rfl
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have he : insert r.1 ((W.erase r.1).filter fun k => p a ≠ some k) = W.erase j := by
        ext k
        simp only [hj, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
        by_cases hk : k = r.1 <;> grind
      rw [← he]
      exact grow_valid h hr ha ht
    · exact h.valid q hq
  · intro q hq b hb
    have hbt : b ∉ T := fun h' => hb (Finset.mem_insert_of_mem h')
    have hba : b ≠ a := fun h' => hb (h' ▸ Finset.mem_insert_self _ _)
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [put, hba, h.agree r hr b hbt]
    · exact h.agree q hq b hbt

private theorem extend_correct (hbase : Valid E A p) {slots : List S} (hs : ∀ a, a ∈ slots)
    (hall : ∀ U : Finset J, U.card ≤ (U.biUnion E).card) {W : Finset J} (hAW : A ⊆ W)
    {fuel : Nat} {rows : List (Row J S)} {T : Finset S} (h : SearchInv E p W rows T)
    (hfuel : W.card - (reached rows).card < fuel) :
    ∃ q, extend E slots p fuel rows T = some q ∧ Valid E W q := by
  induction fuel generalizing rows T with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨⟨r, a⟩, hc⟩ := choose_progress h hs hall
    obtain ⟨hr, ha, ht⟩ := choose_some hc
    simp only [extend, hc]
    cases hb : p a with
    | none => exact ⟨_, rfl, grow_free h hr ha ht hb⟩
    | some j =>
      have hjW : j ∈ W := hAW ((hbase.jobs j).mpr ⟨a, hb⟩)
      have hnew := grow_occupied h hr ha ht hb hjW hbase.unique
      have hc' := h.card
      have hnewc := hnew.card
      rw [Finset.card_insert_of_notMem ht] at hnewc
      have hle := Finset.card_le_card hnew.subset
      exact ih hnew (by omega)

theorem augment_correct (hbase : Valid E A p) {slots : List S} (hs : ∀ a, a ∈ slots)
    (hall : ∀ U : Finset J, U.card ≤ (U.biUnion E).card) {i : J} (hi : i ∉ A)
    {fuel : Nat} (hf : A.card < fuel) :
    ∃ q, augment E slots p i fuel = some q ∧ Valid E (insert i A) q := by
  have hstart : SearchInv E p (insert i A) [(i, p)] ∅ := by
    constructor
    · simp [reached]
    · simp [reached]
    · intro a j ha
      have hjA := (hbase.jobs j).mpr ⟨a, ha⟩
      have hne : j ≠ i := fun hh => hi (hh ▸ hjA)
      simp [reached, hne]
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      simpa [hi] using hbase
    · intro r hr a _
      simp only [List.mem_singleton] at hr
      subst r
      rfl
  apply extend_correct hbase hs hall (Finset.subset_insert i A) hstart
  simp [reached, Finset.card_insert_of_notMem hi, hf]

theorem matchJobs_correct {slots : List S} (hs : ∀ a, a ∈ slots)
    (hall : ∀ U : Finset J, U.card ≤ (U.biUnion E).card)
    {jobs : List J} (hn : jobs.Nodup) (hd : ∀ j ∈ jobs, j ∉ A) (hbase : Valid E A p)
    {fuel : Nat} (hf : A.card + jobs.length ≤ fuel) :
    ∃ q, matchJobs E slots fuel jobs p = some q ∧ Valid E (jobs.toFinset ∪ A) q := by
  induction jobs generalizing p A with
  | nil => exact ⟨p, rfl, by simpa using hbase⟩
  | cons i jobs ih =>
    have hi : i ∉ A := hd i (List.mem_cons_self ..)
    have hf' : A.card < fuel := by simp at hf; omega
    obtain ⟨p', hp', hm'⟩ := augment_correct hbase hs hall hi hf'
    have hnj := List.nodup_cons.mp hn
    have hd' (j : J) (hj : j ∈ jobs) : j ∉ insert i A := by
      intro hj'
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact hnj.1 hj
      · exact hd j (List.mem_cons_of_mem _ hj) hj'
    have hfc : (insert i A).card + jobs.length ≤ fuel := by
      rw [Finset.card_insert_of_notMem hi]
      simp only [List.length_cons] at hf
      omega
    obtain ⟨q, hq, hm⟩ := ih hnj.2 hd' hm' hfc
    refine ⟨q, by simp [matchJobs, hp', hq], ?_⟩
    have he : (i :: jobs).toFinset ∪ A = jobs.toFinset ∪ insert i A := by
      ext j
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    exact he.symm ▸ hm

#print axioms augment_correct
#print axioms matchJobs_correct

end Proofs

end SlotMatcher
