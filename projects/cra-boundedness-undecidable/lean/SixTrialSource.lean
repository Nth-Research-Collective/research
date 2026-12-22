import SixSource
import Compression

namespace SixTrialSource

open Counter SixSource
open Nat.Partrec (Code)

private theorem virtual_eval (c : Code) :
    ∃ p : Frag ℕ, Adds p (fun s => emit c (s 0) (s 1)) 2 3 := by
  have h := Nat.Primrec'.prim_iff₂.mpr (prim_emit c)
  simpa [values, List.Vector.head_ofFn, List.Vector.tail_ofFn] using
    compile h (fun i : Fin 2 => i.val) 2 3
      (fun i => by have := i.isLt; omega) (by decide) (fun i => by have := i.isLt; omega)

theorem virtual_emit (c : Code) : ∃ p : Frag ℕ, ∀ z u,
    Runs p (codeStore z) u ↔ ∃ w, u = codeStore (emit c z w) := by
  obtain ⟨ev, hev⟩ := virtual_eval c
  let finish := ev * (transfer 0 1 0 * (transfer 1 0 0 * transfer 2 0 1))
  refine ⟨(atom (.inc 1)).star * finish, fun z u => ?_⟩
  let s := codeStore z
  let guess (w : ℕ) := put s 1 w
  have hguess (v : Store) : Runs (atom (.inc 1)).star s v ↔ ∃ w, v = guess w := by
    simp [runs_star, runs_inc_pow, s, guess, codeStore]
  have hfinish (w : ℕ) : Exact finish (guess w) (codeStore (emit c z w)) := by
    have hblank : Blank (guess w) 3 := by
      intro i hi
      simp [guess, s, codeStore, show i ≠ 1 by omega, show i ≠ 0 by omega]
    let a := put (guess w) 2 (emit c z w)
    let b := put a 0 0
    let d := put b 1 0
    have ha : Exact ev (guess w) a := by
      simpa [a, guess, s, codeStore] using hev (guess w) hblank
    have hb : Exact (transfer 0 1 0) a b := exact_clear a (by decide)
    have hd : Exact (transfer 1 0 0) b d := exact_clear b (by decide)
    have he : put (put d 2 0) 0 (d 0 + 1 * d 2) = codeStore (emit c z w) := by
      funext i
      by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;> by_cases h₂ : i = 2 <;>
        simp_all [a, b, d, guess, s, codeStore]
    have ht := exact_transfer d (show 2 ≠ 0 by decide) 1
    rw [he] at ht
    exact ha.seq (hb.seq (hd.seq ht))
  change Runs ((atom (.inc 1)).star * finish) s u ↔ _
  rw [runs_mul]
  simp only [hguess]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, hu⟩
    exact ⟨w, (hfinish w u).mp hu⟩
  · rintro ⟨w, hw⟩
    exact ⟨guess w, ⟨w, rfl⟩, (hfinish w u).mpr hw⟩

/-- Clipping preserves the endpoint, not only existence of a successful run. -/
theorem runs_clip_endpoint (p : Frag ℕ) {n : ℕ} (hn : 0 < n) (hbound : addrBound p ≤ n)
    (s : Store) (u : Cfg (Fin n)) :
    Runs (p.map (Op.rename (clip n hn))) (restrict s) u ↔
      ∃ t, Runs p s t ∧ u = restrict t := by
  have hk {w : List (Op ℕ)} (hw : w ∈ p.matches') :
      run (w.map (Op.rename (clip n hn))) (restrict s) = (run w s).map restrict :=
    run_clip hn w s (fun a ha => lt_of_lt_of_le (addrBound_spec p hw a ha) hbound)
  constructor
  · rintro ⟨w, hw, hr⟩
    rw [RegularExpression.matches'_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [hk hv] at hr
    cases h : run v s with
    | none => simp [h] at hr
    | some t => exact ⟨t, ⟨v, hv, h⟩, by simpa [h, eq_comm] using hr⟩
  · rintro ⟨t, ⟨w, hw, hr⟩, rfl⟩
    refine ⟨w.map (Op.rename (clip n hn)), ?_, ?_⟩
    · rw [RegularExpression.matches'_map]
      exact ⟨w, hw, rfl⟩
    · rw [hk hw, hr]
      rfl

theorem packed_emit {T : Test} (hT : Computable T) : ∃ p : Frag Bool, ∀ z (u : Two),
    Runs p (pairStore (2 ^ z) 0) u ↔ ∃ n, eligible T z n ∧ u = pairStore (2 ^ n) 0 := by
  obtain ⟨c, hc⟩ := exists_code hT
  obtain ⟨p, hp⟩ := virtual_emit c
  let k := addrBound p + 1
  have hk : 0 < k := by dsimp [k]; omega
  let P := firstPrimes k
  have hP (i : Fin k) : (P i).Prime := Nat.prime_nth_prime i.val
  have hi : Function.Injective P := fun _ _ h => Fin.ext
    (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  let q := p.map (Op.rename (clip k hk))
  let r := substitute (opFragment P) q
  have hr : Sim (packed P) q r := substitute_sim _ (macro_sim hP hi) q
  have hpack (j : ℕ) : packed P (restrict (codeStore j)) = pairStore (2 ^ j) 0 :=
    congrArg (fun n => pairStore n 0) (encode_input k hk j)
  refine ⟨r, fun z u => ?_⟩
  rw [← hpack z, hr]
  constructor
  · rintro ⟨v, hv, hu⟩
    obtain ⟨t, ht, rfl⟩ := (runs_clip_endpoint p hk (Nat.le_succ _) _ _).mp hv
    obtain ⟨w, rfl⟩ := (hp z t).mp ht
    exact ⟨emit c z w, (emit_range hc z _).mp ⟨w, rfl⟩, hu.trans (hpack _)⟩
  · rintro ⟨n, hn, hu⟩
    obtain ⟨w, hw⟩ := (emit_range hc z n).mpr hn
    refine ⟨restrict (codeStore n), ?_, hu.trans (hpack n).symm⟩
    exact (runs_clip_endpoint p hk (Nat.le_succ _) _ _).mpr
      ⟨codeStore n, (hp z _).mpr ⟨w, congrArg codeStore hw.symm⟩, rfl⟩

def drain (m : ℕ) : Frag Bool := atom (.dec false) ^ m * atom (.zero false)

theorem runs_drain (m n : ℕ) (u : Two) :
    Runs (drain m) (pairStore n 0) u ↔ m = n ∧ u = pairStore 0 0 := by
  simp only [drain, runs_mul, runs_dec_pow, pairStore_false, pairStore_update_false, runs_zero]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, hz, rfl⟩
    rw [pairStore_false] at hz
    have hm : m = n := by omega
    simp [hm]
  · rintro ⟨rfl, rfl⟩
    exact ⟨pairStore 0 0, ⟨le_rfl, by simp⟩, rfl, rfl⟩

/-- The prefix loads the instance. The separate drain phase measures the
    endpoint of the compressed evaluator. -/
def legalDrain (p : Frag Bool) (z m : ℕ) : Prop :=
  Runs ((atom (.inc false) ^ (2 ^ z) * p) * drain m) (pairStore 0 0) (pairStore 0 0)

theorem legal_drain_spectrum {T : Test} (hT : Computable T) : ∃ p : Frag Bool, ∀ z m,
    legalDrain p z m ↔ ∃ n, eligible T z n ∧ m = 2 ^ n := by
  obtain ⟨p, hp⟩ := packed_emit hT
  refine ⟨p, fun z m => ?_⟩
  have hload (v : Two) : Runs (atom (.inc false) ^ (2 ^ z)) (pairStore 0 0) v ↔
      v = pairStore (2 ^ z) 0 := by simp [runs_inc_pow]
  simp only [legalDrain, runs_mul, hload]
  constructor
  · rintro ⟨u, ⟨_, rfl, h⟩, hd⟩
    obtain ⟨n, hn, rfl⟩ := (hp z u).mp h
    exact ⟨n, hn, ((runs_drain _ _ _).mp hd).1⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨pairStore (2 ^ n) 0, ⟨pairStore (2 ^ z) 0, rfl, (hp z _).mpr ⟨n, hn, rfl⟩⟩,
      (runs_drain _ _ _).mpr ⟨rfl, rfl⟩⟩

theorem drain_bounded_iff {T : Test} {p : Frag Bool} {z : ℕ}
    (h : ∀ m, legalDrain p z m ↔ ∃ n, eligible T z n ∧ m = 2 ^ n) :
    (∃ M, ∀ m, legalDrain p z m → m ≤ M) ↔ ∃ a, ∀ b, T (z, a, b) = true := by
  rw [← eligible_bounded_iff]
  have hpow (n : ℕ) : n < (2 : ℕ) ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n hn => (hpow n).le.trans (hM (2 ^ n) ((h _).mpr ⟨n, hn, rfl⟩))⟩
  · rintro ⟨M, hM⟩
    refine ⟨2 ^ M, fun m hm => ?_⟩
    obtain ⟨n, hn, rfl⟩ := (h m).mp hm
    exact Nat.pow_le_pow_right (by decide) (hM n hn)

/-- False and true constant matrices give the two boundary cases. -/
theorem spectrum_controls :
    (∃ p : Frag Bool, ∀ m, legalDrain p 0 m ↔ ∃ n : ℕ, m = 2 ^ n) ∧
    (∃ p : Frag Bool, ∀ m, legalDrain p 0 m ↔ m = 1) := by
  obtain ⟨pF, hF⟩ := legal_drain_spectrum (Computable.const (α := ℕ × ℕ × ℕ) false)
  obtain ⟨pT, hT⟩ := legal_drain_spectrum (Computable.const (α := ℕ × ℕ × ℕ) true)
  constructor
  · exact ⟨pF, fun m => by simp [hF, eligible]⟩
  · refine ⟨pT, fun m => ?_⟩
    have he (n : ℕ) : eligible (fun _ => true) 0 n ↔ n = 0 := by
      cases n with
      | zero => simp [eligible]
      | succ n =>
        constructor
        · intro h
          obtain ⟨_, hf⟩ := h 0 (Nat.zero_lt_succ n)
          cases hf
        · intro h
          omega
    simp [hT, he]

end SixTrialSource

#print axioms SixTrialSource.legal_drain_spectrum
#print axioms SixTrialSource.drain_bounded_iff
#print axioms SixTrialSource.spectrum_controls
