import SixAmplify
import SixCompile
import Sigma2Upper

namespace SixInteger

open Challenge BinaryCRA

theorem bounded_iff (D : OpDFA) (z : ℕ) :
    Bounded (SixCompile.compile D z) ↔ ∃ M : ℕ, ∀ m,
      SixTrials.LegalLength (SixParse.language (RegexDFA.prefixDFA D (2 ^ z) (Nat.two_pow_pos z))) m → m ≤ M := by
  let E := RegexDFA.prefixDFA D (2 ^ z) (Nat.two_pow_pos z)
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun m hm => Nat.le_of_not_gt fun h => ?_⟩
    obtain ⟨w, hw⟩ := SixAmplify.above E m k h hm
    have hc := hk w
    rw [SixCompile.compile_eq, SixRows.cost_int] at hc
    exact (not_lt_of_ge hc.le) hw
  · rintro ⟨M, hM⟩
    refine ⟨M + 1, fun w => ?_⟩
    apply lt_of_le_of_lt (SixCompile.integer_bound D z (t := M) (by positivity)
      (fun m hm => by exact_mod_cast hM m hm) w)
    exact_mod_cast Nat.lt_succ_self M

theorem hardness (T : SixSource.Test) (hT : Computable T) :
    ∃ compile : ℕ → Code 6, Computable compile ∧ ∀ z,
      Admissible (compile z) ∧ (Bounded (compile z) ↔ ∃ a : ℕ, ∀ b : ℕ, T (z, a, b) = true) := by
  obtain ⟨D, hD⟩ := SixSpectrum.dfa_spectrum hT
  refine ⟨SixCompile.compile D, SixCompile.computable_compile D, fun z =>
    ⟨SixCompile.compile_admissible D z, ?_⟩⟩
  rw [bounded_iff, ← SixSource.eligible_bounded_iff T z]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun n hn => ?_⟩
    have hp (i : ℕ) : i ≤ (2 : ℕ) ^ i := by
      induction i with
      | zero => decide
      | succ i ih => have h := Nat.two_pow_pos i; rw [pow_succ]; omega
    exact (hp n).trans (hM (2 ^ n) ((hD z _).mpr ⟨n, hn, rfl⟩))
  · rintro ⟨M, hM⟩
    refine ⟨2 ^ M, fun m hm => ?_⟩
    obtain ⟨n, hn, rfl⟩ := (hD z m).mp hm
    exact Nat.pow_le_pow_right (by decide) (hM n hn)

private theorem prim_empty {α : Type} [Primcodable α] : Primrec (List.isEmpty : List α → Bool) :=
  (Primrec.beq.comp Primrec.list_length (Primrec.const 0)).of_eq fun xs => by cases xs <;> rfl

private theorem prim_all {α β : Type} [Primcodable α] [Primcodable β]
    {xs : α → List β} {f : α → β → Bool} (hx : Primrec xs) (hf : Primrec₂ f) :
    Primrec fun a => (xs a).all (f a) := by
  have h : Primrec₂ (fun a (p : β × Bool) => f a p.1 && p.2) :=
    Primrec.and.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  apply (Primrec.list_foldr hx (Primrec.const true) h).of_eq
  intro a
  induction xs a with
  | nil => rfl
  | cons b bs ih => simp [List.foldr_cons, ih]

private theorem prim_nodup {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec fun xs : List α => decide xs.Nodup := by
  let step := fun (_ : List α) (p : α × List α × Bool) =>
    !(decide (p.2.1.idxOf p.1 < p.2.1.length)) && p.2.2
  have hlist : Primrec (fun p : List α × (α × List α × Bool) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have helem : Primrec (fun p : List α × (α × List α × Bool) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hidx : Primrec₂ fun (_ : List α) (p : α × List α × Bool) => p.2.1.idxOf p.1 :=
    Primrec.list_idxOf.comp helem hlist
  have hlen : Primrec₂ fun (_ : List α) (p : α × List α × Bool) => p.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hs : Primrec₂ step := Primrec.and.comp (Primrec.not.comp (Primrec.nat_lt.comp hidx hlen).decide)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_rec Primrec.id (Primrec.const true) hs).of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (!decide (xs.idxOf x < xs.length) &&
      List.recOn (id xs) true (fun b l IH => step xs (b, l, IH))) = decide ((x :: xs).Nodup)
    rw [ih]
    by_cases hx : x ∈ xs <;> simp [List.idxOf_lt_length_iff, List.nodup_cons, hx]

private theorem prim_shift : Primrec fun c : ℤ => decide (-1 ≤ c ∧ c ≤ 1) := by
  have hc (i : ℤ) : Primrec fun c : ℤ => decide (c = i) := (Primrec.eq.comp Primrec.id (Primrec.const i)).decide
  apply (Primrec.or.comp (Primrec.or.comp (hc (-1)) (hc 0)) (hc 1)).of_eq
  intro c
  have h : (-1 ≤ c ∧ c ≤ 1) ↔ (c = -1 ∨ c = 0) ∨ c = 1 := by omega
  by_cases h₁ : c = -1 <;> by_cases h₂ : c = 0 <;> by_cases h₃ : c = 1 <;> simp [h, h₁, h₂, h₃]

private theorem prim_terms (r : ℕ) : Primrec (@unitTerms r) :=
  Primrec.and.comp (Primrec.not.comp prim_empty)
    (prim_all Primrec.id ((prim_shift.comp Primrec.snd).comp Primrec.snd))

private theorem prim_terms_inputs (r : ℕ) :
    Primrec (fun ts : List (Fin r × ℤ) => ts.map Prod.fst) := by
  have h : Primrec₂ (fun (_ : List (Fin r × ℤ)) (t : Fin r × ℤ) => t.1) :=
    Primrec.fst.comp Primrec.snd
  exact Primrec.list_map Primrec.id h

private theorem prim_inputs (r : ℕ) : Primrec (@inputs r) := by
  have hL : Primrec₂ (fun (_ : Expr r) (_ : ℤ) => ([] : List (Fin r))) := Primrec.const _
  have hR : Primrec₂ (fun (_ : Expr r) (ts : List (Fin r × ℤ)) => ts.map Prod.fst) :=
    (prim_terms_inputs r).comp Primrec.snd
  exact (Primrec.sumCasesOn Primrec.id hL hR).of_eq fun e => by cases e <;> rfl

private theorem prim_update (r : ℕ) : Primrec (@unitUpdate r) := by
  have hL : Primrec₂ (fun (_ : Expr r) (x : ℤ) => decide (x = 0)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const (0 : ℤ))).decide
  have hR : Primrec₂ (fun (_ : Expr r) (ts : List (Fin r × ℤ)) => unitTerms ts) :=
    (prim_terms r).comp Primrec.snd
  exact (Primrec.sumCasesOn Primrec.id hL hR).of_eq fun e => by cases e <;> rfl

private theorem prim_output (r : ℕ) : Primrec (@unitOutput r) := by
  have hL : Primrec₂ (fun (_ : Expr r) (_ : ℤ) => false) := Primrec.const false
  have hR : Primrec₂ (fun (_ : Expr r) (ts : List (Fin r × ℤ)) =>
      unitTerms ts && decide ((ts.map Prod.fst).Nodup)) :=
    (Primrec.and.comp (prim_terms r) (prim_nodup.comp (prim_terms_inputs r))).comp Primrec.snd
  exact (Primrec.sumCasesOn Primrec.id hL hR).of_eq fun e => by cases e <;> rfl

private theorem prim_edge (r : ℕ) : Primrec₂ (@edgeOK r) := by
  let rows := fun (p : ℕ × Edge r) => p.2.2
  have hrows : Primrec rows := Primrec.snd.comp Primrec.snd
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).decide
    (Primrec.eq.comp (Primrec.list_length.comp hrows) (Primrec.const r)).decide)
    (prim_all hrows ((prim_update r).comp Primrec.snd)))
    (prim_nodup.comp (Primrec.list_flatMap hrows ((prim_inputs r).comp Primrec.snd)))

def admissibleBool {r : ℕ} (A : Code r) : Bool :=
  !A.isEmpty && A.all (fun (lo, hi, out) => edgeOK A.length lo && edgeOK A.length hi && unitOutput out)

theorem prim_admissible (r : ℕ) : Primrec (@admissibleBool r) := by
  unfold admissibleBool
  apply Primrec.and.comp (Primrec.not.comp prim_empty)
  apply prim_all Primrec.id
  have hn : Primrec (fun p : Code r × Row r => p.1.length) := Primrec.list_length.comp Primrec.fst
  exact Primrec.and.comp (Primrec.and.comp
    ((prim_edge r).comp hn (Primrec.fst.comp Primrec.snd))
    ((prim_edge r).comp hn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    ((prim_output r).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

theorem answer : SixChallenge.frozen := by
  refine ⟨?_, hardness⟩
  obtain ⟨R, hR, hs⟩ := Sigma2Upper.bounded_sigma2 6
  refine ⟨fun p => admissibleBool p.1 && R p,
    Primrec.and.to_comp.comp ((prim_admissible 6).to_comp.comp Computable.fst) hR, ?_⟩
  intro A
  change (admissibleBool A = true ∧ Bounded A) ↔ _
  rw [hs A]
  constructor
  · rintro ⟨hA, n, hn⟩
    exact ⟨n, fun b => by simp [hA, hn b]⟩
  · rintro ⟨n, hn⟩
    simp only [Bool.and_eq_true] at hn
    exact ⟨(hn 0).1, n, fun b => (hn b).2⟩

end SixInteger

#print axioms SixInteger.bounded_iff
#print axioms SixInteger.hardness
#print axioms SixInteger.answer
