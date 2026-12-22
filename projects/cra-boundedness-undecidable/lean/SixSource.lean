import Source

namespace SixSource

open Encodable Denumerable
open Nat.Partrec (Code)

abbrev Test := ℕ × ℕ × ℕ → Bool

def eligible (T : Test) (z n : ℕ) : Prop := ∀ a < n, ∃ b, T (z, a, b) = false

def badAt (c : Code) (z a b t : ℕ) : Prop :=
  c.evaln t (encode (z, a, b)) = some (encode false)

instance (c : Code) (z a b t : ℕ) : Decidable (badAt c z a b t) :=
  inferInstanceAs (Decidable (_ = _ : Prop))

def certified (c : Code) (z n t : ℕ) : Bool :=
  (List.range n).all fun a => (List.range t).any fun b => decide (badAt c z a b t)

theorem certified_iff {c : Code} {z n t : ℕ} :
    certified c z n t = true ↔ ∀ a < n, ∃ b < t, badAt c z a b t := by
  simp [certified, List.all_eq_true, List.any_eq_true, List.mem_range]

def emit (c : Code) (z w : ℕ) : ℕ :=
  bif certified c z w.unpair.1 w.unpair.2 then w.unpair.1 else 0

private theorem prim_badAt (c : Code) :
    PrimrecRel (fun b (p : ℕ × ℕ × ℕ) => badAt c p.1 p.2.1 b p.2.2) := by
  have h₁ : Primrec (fun p : ℕ × (ℕ × ℕ × ℕ) => (p.2.2.2, c)) :=
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.const c))
  have h₂ : Primrec (fun p : ℕ × (ℕ × ℕ × ℕ) => encode (p.2.1, p.2.2.1, p.1)) :=
    Primrec.encode.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))
  exact Primrec.eq.comp (Code.primrec_evaln.comp (h₁.pair h₂)) (Primrec.const _)

private theorem prim_found (c : Code) :
    PrimrecRel (fun a (p : ℕ × ℕ) => ∃ b ∈ List.range p.2, badAt c p.1 a b p.2) := by
  exact (prim_badAt c).exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))

theorem prim_emit (c : Code) : Primrec₂ (emit c) := by
  have h₁ : Primrec (fun p : ℕ × ℕ => p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have h₂ : Primrec (fun p : ℕ × ℕ => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have h : PrimrecPred (fun p : ℕ × ℕ => certified c p.1 p.2.unpair.1 p.2.unpair.2 = true) :=
    ((prim_found c).forall_mem_list.comp (Primrec.list_range.comp h₁)
      (Primrec.fst.pair h₂)).of_eq fun p => by
        simp only [List.mem_range, certified_iff]
  exact (h.decide.of_eq fun p => by simp).cond h₁ (Primrec.const 0)

def Computes (c : Code) (T : Test) : Prop :=
  ∀ z a b, c.eval (encode (z, a, b)) = Part.some (encode (T (z, a, b)))

theorem exists_code {T : Test} (hT : Computable T) : ∃ c, Computes c T := by
  let f (x : ℕ) := encode (T (ofNat (ℕ × ℕ × ℕ) x))
  have hf : Computable f := Computable.encode.comp (hT.comp (Computable.ofNat _))
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨c, fun z a b => ?_⟩
  simp [hc, f]

private theorem bad_sound {c : Code} {T : Test} (hc : Computes c T) {z a b t : ℕ}
    (h : badAt c z a b t) : T (z, a, b) = false := by
  have hm := Code.evaln_sound (show encode false ∈ c.evaln t (encode (z, a, b)) from h)
  rw [hc z a b] at hm
  exact Encodable.encode_injective (Part.mem_some_iff.mp hm).symm

private theorem bad_complete {c : Code} {T : Test} (hc : Computes c T) {z a b : ℕ}
    (h : T (z, a, b) = false) : ∃ t, badAt c z a b t := by
  apply Code.evaln_complete.mp
  rw [hc z a b, h]
  exact Part.mem_some_iff.mpr rfl

private theorem bad_mono {c : Code} {z a b t u : ℕ} (htu : t ≤ u)
    (h : badAt c z a b t) : badAt c z a b u := Code.evaln_mono htu h

private theorem common_bound {c : Code} {T : Test} (hc : Computes c T) (z n : ℕ)
    (h : eligible T z n) : ∃ t, ∀ a < n, ∃ b < t, badAt c z a b t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (fun a ha => h a (by omega))
    obtain ⟨b, hb⟩ := h n (by omega)
    obtain ⟨u, hu⟩ := bad_complete hc hb
    refine ⟨max t (max (b + 1) u), fun a ha => ?_⟩
    by_cases han : a = n
    · subst a
      exact ⟨b, by omega, bad_mono (by omega) hu⟩
    · obtain ⟨j, hj, hj'⟩ := ht a (by omega)
      exact ⟨j, by omega, bad_mono (by omega) hj'⟩

theorem emit_range {c : Code} {T : Test} (hc : Computes c T) (z n : ℕ) :
    (∃ w, emit c z w = n) ↔ eligible T z n := by
  constructor
  · rintro ⟨w, rfl⟩
    by_cases h : certified c z w.unpair.1 w.unpair.2 = true
    · intro a ha
      have ha' : a < w.unpair.1 := by simpa [emit, h] using ha
      obtain ⟨b, _, hb⟩ := certified_iff.mp h a ha'
      exact ⟨b, bad_sound hc hb⟩
    · simp [emit, Bool.eq_false_iff.mpr h, eligible]
  · intro h
    obtain ⟨t, ht⟩ := common_bound hc z n h
    refine ⟨Nat.pair n t, ?_⟩
    simp [emit, Nat.unpair_pair, certified_iff.mpr ht]

theorem eligible_bounded_iff (T : Test) (z : ℕ) :
    (∃ M, ∀ n, eligible T z n → n ≤ M) ↔ ∃ a, ∀ b, T (z, a, b) = true := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra! h
    have hn : eligible T z (M + 1) := by
      intro a _
      obtain ⟨b, hb⟩ := h a
      exact ⟨b, Bool.eq_false_iff.mpr hb⟩
    exact (Nat.not_succ_le_self M) (hM _ hn)
  · rintro ⟨a, ha⟩
    refine ⟨a, fun n hn => ?_⟩
    by_contra! h
    obtain ⟨b, hb⟩ := hn a h
    simp [ha b] at hb

end SixSource

#print axioms SixSource.emit_range
#print axioms SixSource.prim_emit
#print axioms SixSource.eligible_bounded_iff
