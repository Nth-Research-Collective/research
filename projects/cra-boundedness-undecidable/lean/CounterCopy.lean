import Counter

namespace Counter

variable {ι : Type} [DecidableEq ι]

/-- The state invariant specifies every possible completed repetition. -/
theorem runs_counted_pow (p : Frag ι) (f : ℕ → Cfg ι) (N : ℕ)
    (next : ∀ n < N, ∀ t, Runs p (f n) t ↔ t = f (n + 1))
    (stop : ∀ t, ¬ Runs p (f N) t) (n : ℕ) (t : Cfg ι) :
    Runs (p ^ n) (f 0) t ↔ n ≤ N ∧ t = f n := by
  induction n generalizing t with
  | zero =>
    change Runs (1 : Frag ι) (f 0) t ↔ _
    simp [runs_one]
  | succ n ih =>
    simp only [runs_pow_succ, ih]
    constructor
    · rintro ⟨_, ⟨hle, rfl⟩, hp⟩
      rcases lt_or_eq_of_le hle with h | rfl
      · exact ⟨h, (next n h t).mp hp⟩
      · exact (stop t hp).elim
    · rintro ⟨hle, h⟩
      exact ⟨f n, ⟨by omega, rfl⟩, (next n hle t).mpr h⟩

theorem runs_counted (p : Frag ι) (f : ℕ → Cfg ι) (N : ℕ) (i : ι)
    (next : ∀ n < N, ∀ t, Runs p (f n) t ↔ t = f (n + 1))
    (stop : ∀ t, ¬ Runs p (f N) t)
    (exit : ∀ n ≤ N, f n i = 0 ↔ n = N) (t : Cfg ι) :
    Runs (p.star * atom (.zero i)) (f 0) t ↔ t = f N := by
  simp only [runs_mul, runs_star, runs_counted_pow p f N next stop, runs_zero]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, hz, rfl⟩
    rw [(exit n hn).mp hz]
  · rintro rfl
    exact ⟨f N, ⟨N, le_rfl, rfl⟩, (exit N le_rfl).mpr rfl, rfl⟩

def splitBatch (i j h : ι) : Frag ι := batch i j 1 * atom (.inc h)

def splitState (s : Cfg ι) (i j h : ι) (n : ℕ) : Cfg ι :=
  Function.update (moveState s i j 1 n) h (s h + n)

private theorem moveState_update (s : Cfg ι) {i j h : ι} (hhi : h ≠ i) (hhj : h ≠ j)
    (k n v : ℕ) :
    moveState (Function.update s h v) i j k n = Function.update (moveState s i j k n) h v := by
  funext x
  by_cases hi : x = i <;> by_cases hj : x = j <;> by_cases hh : x = h <;>
    simp_all [moveState, Function.update, Ne.symm hhi, Ne.symm hhj]

private theorem splitState_first (s : Cfg ι) {i j h : ι} (hih : i ≠ h) (n : ℕ) :
    splitState s i j h n i = s i - n := by
  simp [splitState, moveState, hih]

private theorem splitState_zero (s : Cfg ι) (i j h : ι) : splitState s i j h 0 = s := by
  simp [splitState, moveState_zero]

theorem runs_splitBatch (s t : Cfg ι) {i j h : ι} (hij : i ≠ j) (hih : i ≠ h)
    (hjh : j ≠ h) (n : ℕ) :
    Runs (splitBatch i j h) (splitState s i j h n) t ↔
      n < s i ∧ t = splitState s i j h (n + 1) := by
  simp only [splitBatch, runs_mul, runs_batch _ _ hij, runs_atom, step, Option.some.injEq]
  have he : Function.update (moveState (splitState s i j h n) i j 1 1) h
      (moveState (splitState s i j h n) i j 1 1 h + 1) = splitState s i j h (n + 1) := by
    unfold splitState
    rw [moveState_update _ (Ne.symm hih) (Ne.symm hjh), moveState_succ _ hij]
    simp [Nat.add_assoc]
  rw [splitState_first s hih]
  constructor
  · rintro ⟨_, ⟨hp, rfl⟩, ht⟩
    exact ⟨by omega, ht.symm.trans he⟩
  · rintro ⟨hn, ht⟩
    exact ⟨_, ⟨by omega, rfl⟩, he.trans ht.symm⟩

def splitDrain (i j h : ι) : Frag ι := (splitBatch i j h).star * atom (.zero i)

theorem runs_splitDrain (s t : Cfg ι) {i j h : ι} (hij : i ≠ j) (hih : i ≠ h)
    (hjh : j ≠ h) :
    Runs (splitDrain i j h) s t ↔ t = splitState s i j h (s i) := by
  have he := runs_counted (splitBatch i j h) (splitState s i j h) (s i) i
    (fun n hn u => by simp [runs_splitBatch s u hij hih hjh n, hn])
    (fun u => by simp [runs_splitBatch s u hij hih hjh (s i)])
    (fun n hn => by rw [splitState_first s hih]; omega) t
  simpa only [splitDrain, splitState_zero] using he

/-- Add the source to the destination. Restore the source and clear the scratch counter. -/
def copyAdd (i j h : ι) : Frag ι :=
  (atom (.zero h) * splitDrain i j h) * transfer h i 1

theorem runs_copyAdd (s t : Cfg ι) {i j h : ι} (hij : i ≠ j) (hih : i ≠ h)
    (hjh : j ≠ h) :
    Runs (copyAdd i j h) s t ↔ s h = 0 ∧ t = Function.update s j (s j + s i) := by
  simp only [copyAdd, runs_mul, runs_zero, runs_splitDrain _ _ hij hih hjh,
    runs_transfer _ _ (Ne.symm hih)]
  have he (hz : s h = 0) :
      moveState (splitState s i j h (s i)) h i 1 (splitState s i j h (s i) h) =
        Function.update s j (s j + s i) := by
    funext x
    by_cases hi : x = i <;> by_cases hj : x = j <;> by_cases hh : x = h <;>
      simp_all [splitState, moveState, Function.update, Ne.symm hij, Ne.symm hih, Ne.symm hjh]
  constructor
  · rintro ⟨_, ⟨_, ⟨hz, rfl⟩, rfl⟩, ht⟩
    exact ⟨hz, ht.trans (he hz)⟩
  · rintro ⟨hz, ht⟩
    exact ⟨_, ⟨s, ⟨hz, rfl⟩, rfl⟩, ht.trans (he hz).symm⟩

theorem copy_control : Runs (copyAdd (0 : Fin 3) 1 2)
    (fun x => if x = 0 then 3 else if x = 1 then 1 else 0)
    (fun x => if x = 0 then 3 else if x = 1 then 4 else 0) := by
  rw [runs_copyAdd _ _ (by decide) (by decide) (by decide)]
  refine ⟨by decide, funext ?_⟩
  decide

theorem copy_dirty_rejected (s t : Cfg (Fin 3)) (hs : s 2 ≠ 0) :
    ¬ Runs (copyAdd (0 : Fin 3) 1 2) s t := by
  rw [runs_copyAdd _ _ (by decide) (by decide) (by decide)]
  exact fun ht => hs ht.1

end Counter

#print axioms Counter.runs_counted
#print axioms Counter.runs_copyAdd
#print axioms Counter.copy_control
#print axioms Counter.copy_dirty_rejected
