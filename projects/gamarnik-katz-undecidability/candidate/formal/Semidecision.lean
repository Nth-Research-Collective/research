import Challenge
import Mathlib.Tactic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.List.Infix

namespace Semidecision

open Challenge

/-- A later snapshot is obtained by iterating the same deterministic step. -/
theorem trajectory_add (N : Network) (order : EventOrder) (n k : ℕ) :
    trajectory N order (n + k) = (step N order)^[k] (trajectory N order n) := by
  simp only [trajectory]
  rw [show n + k + 1 = k + (n + 1) by omega, Function.iterate_add_apply]

/-- A repeat persists at every later offset, with the whole state retained. -/
theorem repeat_shift (N : Network) (order : EventOrder) {i j : ℕ}
    (h : trajectory N order i = trajectory N order j) (k : ℕ) :
    trajectory N order (i + k) = trajectory N order (j + k) := by
  rw [trajectory_add, trajectory_add, h]

/-- A repeated state bounds every later population by a finite prefix. -/
theorem repeat_implies_bounded (N : Network) (order : EventOrder)
    {i j : ℕ} (hij : i < j)
    (h : trajectory N order i = trajectory N order j) : bounded N order := by
  let B := (Finset.range j).sup fun t => (trajectory N order t).population
  refine ⟨B, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < j
    · exact Finset.le_sup (f := fun t => (trajectory N order t).population)
        (Finset.mem_range.mpr hn)
    · have hj : j ≤ n := Nat.le_of_not_gt hn
      have heq : trajectory N order (n - (j - i)) = trajectory N order n := by
        have hs := repeat_shift N order h (n - j)
        have hleft : i + (n - j) = n - (j - i) := by omega
        have hright : j + (n - j) = n := by omega
        simpa only [hleft, hright] using hs
      rw [← heq]
      exact ih (n - (j - i)) (by omega)

/-- A trajectory contained in a finite set has two equal snapshots. -/
theorem finite_cover_implies_repeat (N : Network) (order : EventOrder)
    (S : Set State) (hfinite : S.Finite)
    (hcover : ∀ t, trajectory N order t ∈ S) :
    ∃ i j, i < j ∧ trajectory N order i = trajectory N order j := by
  letI : Finite S := hfinite.to_subtype
  let f : ℕ → S := fun t => ⟨trajectory N order t, hcover t⟩
  have hn : ¬ Function.Injective f := not_injective_infinite_finite f
  have hex : ∃ a b, a ≠ b ∧ f a = f b := by
    by_contra hc
    apply hn
    intro a b hab
    by_contra hne
    exact hc ⟨a, b, hne, hab⟩
  obtain ⟨a, b, hab, heq⟩ := hex
  have hv : trajectory N order a = trajectory N order b := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, hv⟩
  · exact ⟨b, a, hgt, hv.symm⟩

/-- Repeat detection is complete when each population-bounded invariant is finite. -/
theorem bounded_iff_repeat_of_finite_invariant (N : Network) (order : EventOrder)
    (I : State → Prop) (hinv : ∀ t, I (trajectory N order t))
    (hfinite : ∀ B, {x : State | I x ∧ x.population ≤ B}.Finite) :
    bounded N order ↔ ∃ i j, i < j ∧ trajectory N order i = trajectory N order j := by
  constructor
  · rintro ⟨B, hB⟩
    exact finite_cover_implies_repeat N order _ (hfinite B) (fun t => ⟨hinv t, hB t⟩)
  · rintro ⟨i, j, hij, h⟩
    exact repeat_implies_bounded N order hij h

/-- Population alone is not a complete state description. -/
theorem population_not_injective :
    ∃ x y : State, x.population = y.population ∧ x ≠ y := by
  refine ⟨empty, ⟨1, [], []⟩, rfl, ?_⟩
  decide

/-- Bounded-length lists over a finite alphabet form a finite set. -/
theorem finite_lists_over (α : Type) (S : Set α) (hS : S.Finite) (B : ℕ) :
    {l : List α | l.length ≤ B ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  letI : Finite S := hS.to_subtype
  have h := (List.finite_length_le S B).image (List.map (fun x : S => x.val))
  apply h.subset
  intro l hl
  refine ⟨l.attachWith (fun x => x ∈ S) hl.2, ?_, ?_⟩
  · simpa using hl.1
  · simp

/-- Finite phase, job and service alphabets give finite bounded states. -/
theorem finite_bounded_states (P : ℕ) (J : Set Job) (A : Set Service)
    (hJ : J.Finite) (hA : A.Finite) (B : ℕ) :
    {x : State | x.phase < P ∧ (∀ j ∈ x.waiting, j ∈ J) ∧
      (∀ a ∈ x.serving, a ∈ A) ∧ x.population ≤ B}.Finite := by
  let W := {l : List Job | l.length ≤ B ∧ ∀ j ∈ l, j ∈ J}
  let V := {l : List Service | l.length ≤ B ∧ ∀ a ∈ l, a ∈ A}
  have hw : W.Finite := finite_lists_over Job J hJ B
  have hv : V.Finite := finite_lists_over Service A hA B
  have hp : {p : ℕ | p < P}.Finite := Set.finite_lt_nat P
  let f : State → ℕ × List Job × List Service := fun x => (x.phase, x.waiting, x.serving)
  have hf : Function.Injective f := by
    intro x y h
    cases x
    cases y
    simp only [f, Prod.mk.injEq] at h
    simp_all
  have hprod := hp.prod (hw.prod hv)
  have hpre := hprod.preimage hf.injOn
  apply hpre.subset
  intro x hx
  change x.phase < P ∧ x.waiting ∈ W ∧ x.serving ∈ V
  have hpop : x.waiting.length + x.serving.length ≤ B := hx.2.2.2
  exact ⟨hx.1, ⟨by omega, hx.2.1⟩, ⟨by omega, hx.2.2.1⟩⟩

/-- All suffixes of the finite external route list form a finite alphabet. -/
theorem finite_route_suffixes (N : Network) :
    {j : Job | ∃ stream ∈ N.2.2, j <:+ stream.2}.Finite := by
  have h := (N.2.2.flatMap fun stream => stream.2.tails).finite_toSet
  convert h using 1
  ext j
  simp only [Set.mem_setOf_eq, List.mem_flatMap, List.mem_tails]

/-- An external route belongs to the route-suffix alphabet. -/
theorem external_route_suffix (N : Network) (stream : ℕ × Job)
    (h : stream ∈ N.2.2) : ∃ s ∈ N.2.2, stream.2 <:+ s.2 := by
  exact ⟨stream, h, List.suffix_rfl⟩

/-- Completing a route stage preserves membership in the suffix alphabet. -/
theorem route_suffix_tail (N : Network) (j : Job)
    (h : ∃ s ∈ N.2.2, j <:+ s.2) : ∃ s ∈ N.2.2, j.tail <:+ s.2 := by
  obtain ⟨s, hs, hj⟩ := h
  refine ⟨s, hs, ?_⟩
  simpa using (List.drop_suffix 1 j).trans hj

/-- One finite bound covers service times, including out-of-range classes. -/
def maxService (N : Network) : ℕ := N.2.1.toFinset.sup Prod.snd

theorem service_le_maxService (N : Network) (c : ℕ) :
    N.service c ≤ maxService N := by
  unfold Network.service
  cases h : N.2.1[c]? with
  | none => simp
  | some p =>
    have hm : p ∈ N.2.1 := List.mem_of_getElem? h
    have hb : p.2 ≤ maxService N := by
      exact Finset.le_sup (f := Prod.snd) (List.mem_toFinset.mpr hm)
    simpa [h] using hb

/-- Bounded residuals over finite station and route alphabets are finite. -/
theorem finite_service_alphabet (S : Set ℕ) (J : Set Job) (R : ℕ)
    (hS : S.Finite) (hJ : J.Finite) :
    {a : Service | a.station ∈ S ∧ a.job ∈ J ∧ a.remaining ≤ R}.Finite := by
  let f : Service → ℕ × Job × ℕ := fun a => (a.station, a.job, a.remaining)
  have hf : Function.Injective f := by
    intro x y h
    cases x
    cases y
    simp only [f, Prod.mk.injEq] at h
    simp_all
  have hprod := hS.prod (hJ.prod (Set.finite_le_nat R))
  have hpre := hprod.preimage hf.injOn
  exact hpre.subset (by intro x hx; exact hx)

/-- Finite alphabets and phase control reduce boundedness to repeat detection. -/
theorem bounded_iff_repeat_of_alphabets (N : Network) (order : EventOrder)
    (P : ℕ) (J : Set Job) (A : Set Service) (hJ : J.Finite) (hA : A.Finite)
    (hinv : ∀ t, let x := trajectory N order t
      x.phase < P ∧ (∀ j ∈ x.waiting, j ∈ J) ∧ ∀ a ∈ x.serving, a ∈ A) :
    bounded N order ↔ ∃ i j, i < j ∧ trajectory N order i = trajectory N order j := by
  apply bounded_iff_repeat_of_finite_invariant N order
    (fun x => x.phase < P ∧ (∀ j ∈ x.waiting, j ∈ J) ∧ ∀ a ∈ x.serving, a ∈ A)
    hinv
  intro B
  convert finite_bounded_states P J A hJ hA B using 1
  ext x
  simp only [Set.mem_setOf_eq]
  tauto

/-- Every step has a bounded phase when the network period is positive. -/
theorem step_phase_lt (N : Network) (order : EventOrder) (x : State)
    (hp : 0 < N.period) : (step N order x).phase < N.period := by
  simp only [step]
  exact Nat.mod_lt _ hp

/-- Admissible networks have a positive clock period. -/
theorem admissible_period_pos (N : Network) (h : N.admissible = true) :
    0 < N.period := by
  have hs : 0 < N.1 := by
    simp only [Network.admissible, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  simp only [Network.period]
  omega

/-- The trajectory starts after one step, including at time zero. -/
theorem trajectory_phase_lt (N : Network) (order : EventOrder)
    (hp : 0 < N.period) (t : ℕ) : (trajectory N order t).phase < N.period := by
  have ht : trajectory N order t = step N order ((step N order)^[t] empty) := by
    simp only [trajectory, show t + 1 = 1 + t by omega, Function.iterate_add_apply,
      Function.iterate_one]
  rw [ht]
  exact step_phase_lt N order _ hp

end Semidecision
