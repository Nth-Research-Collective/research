import PrimCompiler

namespace Counter

def Op.reg {ι : Type} : Op ι → ι
  | .inc i | .dec i | .zero i => i

def Op.rename {ι κ : Type} (f : ι → κ) : Op ι → Op κ
  | .inc i => .inc (f i)
  | .dec i => .dec (f i)
  | .zero i => .zero (f i)

def addrBound : Frag ℕ → ℕ
  | .zero | .epsilon => 0
  | .char a => a.reg + 1
  | .plus p q | .comp p q => max (addrBound p) (addrBound q)
  | .star p => addrBound p

theorem addrBound_spec (p : Frag ℕ) {w : List (Op ℕ)} (hw : w ∈ p.matches') :
    ∀ a ∈ w, a.reg < addrBound p := by
  induction p generalizing w with
  | zero => simp at hw
  | epsilon =>
    have h : w = [] := hw
    simp [h]
  | char x =>
    have h : w = [x] := hw
    simp [h, addrBound]
  | plus p q hp hq =>
    change w ∈ p.matches' + q.matches' at hw
    rw [Language.mem_add] at hw
    intro a ha
    rcases hw with hw | hw
    · exact lt_of_lt_of_le (hp hw a ha) (le_max_left ..)
    · exact lt_of_lt_of_le (hq hw a ha) (le_max_right ..)
  | comp p q hp hq =>
    change w ∈ p.matches' * q.matches' at hw
    rw [Language.mem_mul] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact lt_of_lt_of_le (hp hu a h) (le_max_left ..)
    · exact lt_of_lt_of_le (hq hv a h) (le_max_right ..)
  | star p hp =>
    rw [RegularExpression.matches'_star, Language.mem_kstar] at hw
    obtain ⟨ws, rfl, hws⟩ := hw
    intro a ha
    obtain ⟨u, hu, hau⟩ := List.mem_flatten.mp ha
    exact hp (hws u hu) a hau

abbrev restrict {n : ℕ} (s : Store) : Cfg (Fin n) := fun i => s i.val

private theorem restrict_put {n i : ℕ} (s : Store) (h : i < n) (v : ℕ) :
    (restrict (put s i v) : Cfg (Fin n)) = Function.update (restrict s) ⟨i, h⟩ v := by
  funext j
  by_cases he : j.val = i
  · have hj : j = (⟨i, h⟩ : Fin n) := Fin.ext he
    simp [hj]
  · have hj : j ≠ (⟨i, h⟩ : Fin n) := fun h => he (congrArg Fin.val h)
    simp [he, hj]

def clip (n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt i hn⟩

private theorem step_clip {n : ℕ} (hn : 0 < n) (a : Op ℕ) (s : Store) (ha : a.reg < n) :
    step (a.rename (clip n hn)) (restrict s) = (step a s).map restrict := by
  cases a with
  | inc i =>
    change i < n at ha
    simp [Op.rename, clip, Nat.mod_eq_of_lt ha, step, restrict_put s ha]
  | dec i =>
    change i < n at ha
    simp only [Op.rename, clip, Nat.mod_eq_of_lt ha, step]
    change (if 0 < s i then some (Function.update (restrict s) ⟨i, ha⟩ (s i - 1)) else none) = _
    split <;> simp_all [restrict_put s ha]
  | zero i =>
    change i < n at ha
    simp only [Op.rename, clip, Nat.mod_eq_of_lt ha, step]
    change (if s i = 0 then some (restrict s) else none) = _
    split <;> simp_all

theorem run_clip {n : ℕ} (hn : 0 < n) (w : List (Op ℕ)) (s : Store)
    (hw : ∀ a ∈ w, a.reg < n) :
    run (w.map (Op.rename (clip n hn))) (restrict s) = (run w s).map restrict := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, run, step_clip hn a s (hw a (by simp))]
    cases hs : step a s with
    | none => rfl
    | some t => exact ih t (fun b hb => hw b (by simp [hb]))

theorem accept_clip (p : Frag ℕ) {n : ℕ} (hn : 0 < n) (hbound : addrBound p ≤ n) (s : Store) :
    (∃ t, Runs (p.map (Op.rename (clip n hn))) (restrict s) t) ↔ ∃ t, Runs p s t := by
  have hk {w : List (Op ℕ)} (hw : w ∈ p.matches') :
      run (w.map (Op.rename (clip n hn))) (restrict s) = (run w s).map restrict :=
    run_clip hn w s (fun a ha => lt_of_lt_of_le (addrBound_spec p hw a ha) hbound)
  constructor
  · rintro ⟨t, w, hw, hr⟩
    rw [RegularExpression.matches'_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [hk hv] at hr
    cases h : run v s with
    | none => simp [h] at hr
    | some u => exact ⟨u, v, hv, h⟩
  · rintro ⟨t, w, hw, hr⟩
    refine ⟨restrict t, w.map (Op.rename (clip n hn)), ?_, ?_⟩
    · rw [RegularExpression.matches'_map]
      exact ⟨w, hw, rfl⟩
    · rw [hk hw, hr]
      rfl

theorem finite_halting_fragment : ∃ (n : ℕ) (_ : 0 < n) (p : Frag (Fin n)),
    ∀ e : Nat.Partrec.Code, (∃ t, Runs p (restrict (codeStore (Encodable.encode e))) t) ↔ (e.eval 0).Dom := by
  obtain ⟨p, hp⟩ := fixed_halting_fragment
  let n := addrBound p + 1
  have hn : 0 < n := by omega
  exact ⟨n, hn, p.map (Op.rename (clip n hn)), fun e =>
    (accept_clip p hn (by omega) _).trans (hp e)⟩

end Counter

#print axioms Counter.finite_halting_fragment
