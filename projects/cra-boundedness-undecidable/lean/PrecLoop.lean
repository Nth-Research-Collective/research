import CounterCopy
import Mathlib.Computability.Primrec.List

namespace Counter

abbrev Store := Cfg ℕ
abbrev put := @Function.update ℕ (fun _ => ℕ) _

def Blank (s : Store) (b : ℕ) : Prop := ∀ i, b ≤ i → s i = 0

def Exact (p : Frag ℕ) (s t : Store) : Prop := ∀ u, Runs p s u ↔ u = t

def Adds (p : Frag ℕ) (f : Store → ℕ) (out b : ℕ) : Prop :=
  ∀ s, Blank s b → Exact p s (put s out (s out + f s))

def values {n : ℕ} (s : Store) (xs : Fin n → ℕ) : List.Vector ℕ n :=
  List.Vector.ofFn (fun i => s (xs i))

theorem Exact.seq {p q : Frag ℕ} {s t v : Store}
    (hp : Exact p s t) (hq : Exact q t v) : Exact (p * q) s v := by
  intro u
  rw [runs_mul]
  constructor
  · rintro ⟨w, hw, hu⟩
    obtain rfl := (hp w).mp hw
    exact (hq u).mp hu
  · intro hu
    exact ⟨t, (hp t).mpr rfl, (hq u).mpr hu⟩

theorem exact_inc (s : Store) (i : ℕ) : Exact (atom (.inc i)) s (put s i (s i + 1)) := by
  intro u
  rw [runs_atom, step, Option.some.injEq, eq_comm]

theorem exact_dec (s : Store) (i : ℕ) (hi : 0 < s i) :
    Exact (atom (.dec i)) s (put s i (s i - 1)) := by
  intro u
  simp [runs_dec, hi]

theorem exact_transfer (s : Store) {i j : ℕ} (hij : i ≠ j) (k : ℕ) :
    Exact (transfer i j k) s (put (put s i 0) j (s j + k * s i)) := by
  intro u
  rw [runs_transfer _ _ hij]
  have h : moveState s i j k (s i) = put (put s i 0) j (s j + k * s i) := by
    funext x
    by_cases hi : x = i <;> by_cases hj : x = j <;>
      simp_all [moveState]
  rw [h]

def recState (s : Store) (b r j a v : ℕ) : Store :=
  fun i => if i = b then r else if i = b + 1 then j else if i = b + 2 then a
    else if i = b + 3 then v else s i

private theorem rec_at0 (s : Store) (b r j a v : ℕ) : recState s b r j a v b = r := by
  simp [recState]

private theorem rec_at1 (s : Store) (b r j a v : ℕ) : recState s b r j a v (b + 1) = j := by
  simp [recState]

private theorem rec_at2 (s : Store) (b r j a v : ℕ) : recState s b r j a v (b + 2) = a := by
  simp [recState]

private theorem rec_at3 (s : Store) (b r j a v : ℕ) : recState s b r j a v (b + 3) = v := by
  simp [recState]

private theorem rec_blank {s : Store} {b : ℕ} (hs : Blank s (b + 4)) (r j a v : ℕ) :
    Blank (recState s b r j a v) (b + 4) := by
  intro i hi
  simp [recState, show i ≠ b by omega, show i ≠ b + 1 by omega,
    show i ≠ b + 2 by omega, show i ≠ b + 3 by omega, hs i hi]

private theorem rec_values {n : ℕ} (s : Store) {b : ℕ} {xs : Fin n → ℕ}
    (hx : ∀ i, xs i < b) (r j a v : ℕ) : values (recState s b r j a v) xs = values s xs := by
  unfold values
  congr 1
  funext i
  have h := hx i
  simp [recState, show xs i ≠ b by omega, show xs i ≠ b + 1 by omega,
    show xs i ≠ b + 2 by omega, show xs i ≠ b + 3 by omega]

private theorem rec_put0 (s : Store) (b r j a v x : ℕ) :
    put (recState s b r j a v) b x = recState s b x j a v := by
  funext i
  by_cases hi : i = b <;> simp [recState, hi]

private theorem rec_put1 (s : Store) (b r j a v x : ℕ) :
    put (recState s b r j a v) (b + 1) x = recState s b r x a v := by
  funext i
  by_cases hi : i = b + 1 <;> simp [recState, hi]

private theorem rec_put2 (s : Store) (b r j a v x : ℕ) :
    put (recState s b r j a v) (b + 2) x = recState s b r j x v := by
  funext i
  by_cases hi : i = b + 2 <;> simp [recState, hi]

private theorem rec_put3 (s : Store) (b r j a v x : ℕ) :
    put (recState s b r j a v) (b + 3) x = recState s b r j a x := by
  funext i
  by_cases hi : i = b + 3 <;> simp [recState, hi]

def recInput {n : ℕ} (b : ℕ) (xs : Fin n → ℕ) (s : Store) : List.Vector ℕ (n + 2) :=
  s (b + 1) ::ᵥ s (b + 2) ::ᵥ values s xs

def recBody (b : ℕ) (p : Frag ℕ) : Frag ℕ :=
  atom (.dec b) * p * transfer (b + 2) (b + 3) 0 * transfer (b + 3) (b + 2) 1 * atom (.inc (b + 1))

theorem exact_recBody {n b : ℕ} {xs : Fin n → ℕ} {p : Frag ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hx : ∀ i, xs i < b) (hp : Adds p (fun s => g (recInput b xs s)) (b + 3) (b + 4))
    {s : Store} (hs : Blank s (b + 4)) {r : ℕ} (hr : 0 < r) (j a : ℕ) :
    Exact (recBody b p) (recState s b r j a 0)
      (recState s b (r - 1) (j + 1) (g (j ::ᵥ a ::ᵥ values s xs)) 0) := by
  let z := g (j ::ᵥ a ::ᵥ values s xs)
  have hd : Exact (atom (.dec b)) (recState s b r j a 0) (recState s b (r - 1) j a 0) := by
    simpa only [rec_at0, rec_put0] using
      exact_dec (recState s b r j a 0) b (by simpa only [rec_at0] using hr)
  have he : Exact p (recState s b (r - 1) j a 0) (recState s b (r - 1) j a z) := by
    simpa only [recInput, rec_at1, rec_at2, rec_at3, rec_values s hx, Nat.zero_add, rec_put3, z] using
      hp _ (rec_blank hs (r - 1) j a 0)
  have hc : Exact (transfer (b + 2) (b + 3) 0)
      (recState s b (r - 1) j a z) (recState s b (r - 1) j 0 z) := by
    simpa only [rec_at3, Nat.zero_mul, Nat.add_zero, rec_put2, rec_put3] using
      exact_transfer (recState s b (r - 1) j a z) (i := b + 2) (j := b + 3) (by omega) 0
  have ht : Exact (transfer (b + 3) (b + 2) 1)
      (recState s b (r - 1) j 0 z) (recState s b (r - 1) j z 0) := by
    simpa only [rec_at2, rec_at3, Nat.one_mul, Nat.zero_add, rec_put3, rec_put2] using
      exact_transfer (recState s b (r - 1) j 0 z) (i := b + 3) (j := b + 2) (by omega) 1
  have hi : Exact (atom (.inc (b + 1))) (recState s b (r - 1) j z 0)
      (recState s b (r - 1) (j + 1) z 0) := by
    simpa only [rec_at1, rec_put1] using exact_inc (recState s b (r - 1) j z 0) (b + 1)
  exact (((hd.seq he).seq hc).seq ht).seq hi

def recValues {n : ℕ} (g : List.Vector ℕ (n + 2) → ℕ) (xs : List.Vector ℕ n)
    (a : ℕ) (N : ℕ) : ℕ := N.rec a fun j v => g (j ::ᵥ v ::ᵥ xs)

theorem exact_recLoop {n b : ℕ} {xs : Fin n → ℕ} {p : Frag ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hx : ∀ i, xs i < b) (hp : Adds p (fun s => g (recInput b xs s)) (b + 3) (b + 4))
    {s : Store} (hs : Blank s (b + 4)) (N a : ℕ) :
    Exact ((recBody b p).star * atom (.zero b)) (recState s b N 0 a 0)
      (recState s b 0 N (recValues g (values s xs) a N) 0) := by
  let f := fun j => recState s b (N - j) j (recValues g (values s xs) a j) 0
  have hz : recValues g (values s xs) a 0 = a := rfl
  intro t
  have h := runs_counted (recBody b p) f N b
    (fun j hj u => by
      simpa only [f, Nat.sub_sub, recValues] using
        exact_recBody hx hp hs (Nat.sub_pos_of_lt hj) j (recValues g (values s xs) a j) u)
    (fun u => by simp [f, recBody, runs_mul, runs_dec, rec_at0])
    (fun j hj => by simp only [f, rec_at0]; omega) t
  simpa only [f, Nat.sub_zero, Nat.sub_self, hz] using h

theorem exact_copyAdd (s : Store) {i j h : ℕ} (hij : i ≠ j) (hih : i ≠ h)
    (hjh : j ≠ h) (hs : s h = 0) : Exact (copyAdd i j h) s (put s j (s j + s i)) := by
  intro t
  simp [runs_copyAdd _ _ hij hih hjh, hs]

theorem exact_clear (s : Store) {i j : ℕ} (hij : i ≠ j) :
    Exact (transfer i j 0) s (put s i 0) := by
  have hread : put s i 0 j = s j := Function.update_of_ne (Ne.symm hij) ..
  rw [← Function.update_eq_self j (put s i 0), hread]
  simpa only [Nat.zero_mul, Nat.add_zero] using exact_transfer s hij 0

private theorem rec_state_empty {s : Store} {b : ℕ} (hs : Blank s b) :
    recState s b 0 0 0 0 = s := by
  funext i
  simp only [recState]
  split <;> rename_i h
  · exact (hs i (by omega)).symm
  split <;> rename_i h
  · exact (hs i (by omega)).symm
  split <;> rename_i h
  · exact (hs i (by omega)).symm
  split <;> rename_i h
  · exact (hs i (by omega)).symm
  · rfl

def precProgram (i out b : ℕ) (p q : Frag ℕ) : Frag ℕ :=
  copyAdd i b (b + 4) * p * ((recBody b q).star * atom (.zero b)) *
    transfer (b + 1) out 0 * transfer (b + 2) out 1

theorem adds_precProgram {n b i out : ℕ} {xs : Fin n → ℕ} {p q : Frag ℕ}
    {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hx : ∀ j, xs j < b) (hi : i < b) (ho : out < b)
    (hp : Adds p (fun s => f (values s xs)) (b + 2) (b + 4))
    (hq : Adds q (fun s => g (recInput b xs s)) (b + 3) (b + 4)) :
    Adds (precProgram i out b p q) (fun s => recValues g (values s xs) (f (values s xs)) (s i)) out b := by
  intro s hs
  have hs' : Blank s (b + 4) := fun j hj => hs j (by omega)
  have hread : ∀ r j a v, recState s b r j a v out = s out := by
    intro r j a v
    simp [recState, show out ≠ b by omega, show out ≠ b + 1 by omega,
      show out ≠ b + 2 by omega, show out ≠ b + 3 by omega]
  let a := f (values s xs)
  let z := recValues g (values s xs) a (s i)
  have hinit : Exact (copyAdd i b (b + 4)) s (recState s b (s i) 0 0 0) := by
    nth_rw 1 [← rec_state_empty hs]
    have h := exact_copyAdd s (i := i) (j := b) (h := b + 4)
      (by omega) (by omega) (by omega) (hs (b + 4) (by omega))
    rw [hs b le_rfl, Nat.zero_add, ← rec_state_empty hs, rec_put0] at h
    simpa only [rec_state_empty hs] using h
  have hbase : Exact p (recState s b (s i) 0 0 0) (recState s b (s i) 0 a 0) := by
    simpa only [rec_at2, Nat.zero_add, rec_values s hx, rec_put2, a] using
      hp _ (rec_blank hs' (s i) 0 0 0)
  have hloop : Exact ((recBody b q).star * atom (.zero b))
      (recState s b (s i) 0 a 0) (recState s b 0 (s i) z 0) :=
    exact_recLoop hx hq hs' (s i) a
  have hclear : Exact (transfer (b + 1) out 0)
      (recState s b 0 (s i) z 0) (recState s b 0 0 z 0) := by
    simpa only [rec_put1] using exact_clear (recState s b 0 (s i) z 0)
      (i := b + 1) (j := out) (by omega)
  have hfinal : Exact (transfer (b + 2) out 1)
      (recState s b 0 0 z 0) (put s out (s out + z)) := by
    simpa only [rec_at2, hread, Nat.one_mul, rec_put2, rec_state_empty hs] using
      exact_transfer (recState s b 0 0 z 0) (i := b + 2) (j := out) (by omega) 1
  exact (((hinit.seq hbase).seq hloop).seq hclear).seq hfinal

private def sampleStep : Frag ℕ := copyAdd 3 4 5 * copyAdd 0 4 5

private def sampleG (v : List.Vector ℕ 3) : ℕ := v.tail.head + v.tail.tail.head

private theorem sampleStep_adds :
    Adds sampleStep (fun s => sampleG (recInput 1 (fun _ : Fin 1 => 0) s)) 4 5 := by
  intro s hs
  let u := put s 4 (s 4 + s 3)
  have h1 : Exact (copyAdd 3 4 5) s u := by
    intro t
    simp [runs_copyAdd _ _ (by decide : 3 ≠ 4) (by decide : 3 ≠ 5) (by decide : 4 ≠ 5),
      hs 5 le_rfl, u]
  have h2 : Exact (copyAdd 0 4 5) u (put u 4 (u 4 + u 0)) := by
    intro t
    simp [runs_copyAdd _ _ (by decide : 0 ≠ 4) (by decide : 0 ≠ 5) (by decide : 4 ≠ 5),
      hs 5 le_rfl, u]
  simpa [sampleStep, sampleG, recInput, values, u, Function.update_idem, Nat.add_assoc] using
    h1.seq h2

theorem recLoop_control :
    let s : Store := fun i => if i = 0 then 5 else 0
    Exact ((recBody 1 sampleStep).star * atom (.zero 1))
      (recState s 1 3 0 2 0) (recState s 1 0 3 17 0) := by
  dsimp only
  let s : Store := fun i => if i = 0 then 5 else 0
  have hs : Blank s 5 := by
    intro i hi
    simp [s, show i ≠ 0 by omega]
  have he : recValues sampleG (values s (fun _ : Fin 1 => 0)) 2 3 = 17 := by decide
  simpa only [he, s] using
    exact_recLoop (b := 1) (fun _ : Fin 1 => by decide) sampleStep_adds hs 3 2

end Counter

#print axioms Counter.exact_recLoop
#print axioms Counter.adds_precProgram
#print axioms Counter.recLoop_control
