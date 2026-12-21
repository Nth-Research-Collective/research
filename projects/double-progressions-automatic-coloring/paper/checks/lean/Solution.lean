import Challenge
import DoubleAP

namespace Solution
open DoubleAP

private theorem rank_eq {C : Type} [DecidableEq C] (f : Nat → C) (c : C) (n : Nat) :
    Challenge.occurrenceRank f c n = rank f c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Challenge.occurrenceRank, List.range_succ, List.countP_append, List.countP_cons,
      List.countP_nil] at ih ⊢
    rw [ih, rank]
    simp

private def run {S : Type} (b : Nat) (hb : 2 ≤ b) (s : S) (tr : S → Nat → S) (n : Nat) : S :=
  (Challenge.digitsRev b hb n).foldr (fun d q => tr q d) s

private theorem run_eq {S : Type} (b : Nat) (hb : 2 ≤ b) (s : S) (tr : S → Nat → S)
    (v : Nat → S) (hz : s = v 0) (hv : ∀ n, v n = tr (v (n/b)) (n%b)) (n : Nat) :
    run b hb s tr n = v n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [run, Challenge.digitsRev] using hz
    · have hlt : n/b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have hh := ih (n/b) hlt
      rw [hv n, ← hh]
      unfold run
      rw [Challenge.digitsRev, dite_eq_right hn, List.foldr_cons]

def initial : Fin 31 × Fin 352 := (30, 0)

def next (q : Fin 31 × Fin 352) (d : Nat) : Fin 31 × Fin 352 :=
  let z := 68*q.2.val+d
  (step q.1.val (z/352), ⟨z%352, by omega⟩)

def output (q : Fin 31 × Fin 352) : Hue :=
  let p := grp q.2.val
  (p, decide (seen p q.2.val ≤ q.1.val))

private def state (n : Nat) : Fin 31 × Fin 352 :=
  (letter (n/352), ⟨n%352, by omega⟩)

private theorem state_eq (n : Nat) : state n = next (state (n/68)) (n%68) := by
  have hq : (n/352)/68 = (n/68)/352 := by omega
  have hd : (n/352)%68 = (68*((n/68)%352)+n%68)/352 := by omega
  have hr : n%352 = (68*((n/68)%352)+n%68)%352 := by omega
  apply Prod.ext
  · change letter (n/352) = step (letter ((n/68)/352)).val ((68*((n/68)%352)+n%68)/352)
    rw [let_eq (n/352), hq, hd]
  · apply Fin.ext
    exact hr

theorem automatic_color : Challenge.Realizes 68 (by decide) initial next output color := by
  refine ⟨by decide +kernel, ?_⟩
  intro n
  change output (run 68 (by decide) initial next n) = color n
  rw [run_eq 68 (by decide) initial next state (by decide +kernel) state_eq n]
  rfl

theorem automatic_bit : Challenge.Realizes 9 (by decide) false Binary.child id Binary.bit := by
  refine ⟨by decide +kernel, ?_⟩
  intro n
  change run 9 (by decide) false Binary.child n = Binary.bit n
  exact run_eq 9 (by decide) false Binary.child Binary.bit (by decide +kernel) Binary.bit_def n

private theorem witness {C : Type} [DecidableEq C] (f : Nat → C) (c : C) (s m : Nat)
    (h : rank f c s < rank f c (s+m)) : ∃ r, r < m ∧ f (s+r) = c := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    by_cases eq : f (s+m) = c
    · exact ⟨m, by omega, eq⟩
    · rw [show s+(m+1)=(s+m)+1 by omega, rank, ite_eq_right eq, Nat.add_zero] at h
      obtain ⟨r, hr, hc⟩ := ih h
      exact ⟨r, by omega, hc⟩

theorem all_colors (n : Nat) (c : Hue) : ∃ r : Fin 352, color (352*n+r.val) = c := by
  obtain ⟨p,b⟩ := c
  have delta := rank_prefix p n 352 (by omega)
  rw [seen_end] at delta
  have hle := (letter n).isLt
  have h : rank color (p,b) (352*n) < rank color (p,b) (352*n+352) := by
    cases b <;> omega
  obtain ⟨r, hr, hc⟩ := witness color (p,b) (352*n) 352 h
  exact ⟨⟨r,hr⟩,hc⟩

theorem answer : Challenge.frozen := by
  refine ⟨⟨color, initial, next, output, automatic_color, ?_, all_colors⟩,
    ⟨Binary.bit, false, Binary.child, automatic_bit, ?_⟩⟩
  · intro x d h
    obtain ⟨hd, h1, h2, hr⟩ := h
    simp only [rank_eq] at hr
    exact avoids_double_three x d hd h1 (h1.symm.trans h2) hr
  · intro x d h
    obtain ⟨⟨hd, h1, h2, hr⟩, h3, hs⟩ := h
    simp only [rank_eq] at hr hs
    exact Binary.avoids_double_four x d hd h1 (h1.symm.trans h2) (h2.symm.trans h3) hr hs

end Solution
