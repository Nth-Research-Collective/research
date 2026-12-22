import PrecLoop
import Source

namespace Counter

def Compiles {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (xs : Fin n → ℕ) (o b : ℕ), (∀ i, xs i < b) → o < b → (∀ i, xs i ≠ o) →
    ∃ p : Frag ℕ, Adds p (fun s => f (values s xs)) o b

private def stages (p : ℕ → Frag ℕ) : ℕ → Frag ℕ
  | 0 => 1
  | n + 1 => stages p n * p n

private theorem exact_stages (p : ℕ → Frag ℕ) (f : ℕ → Store) (n : ℕ)
    (h : ∀ j < n, Exact (p j) (f j) (f (j + 1))) : Exact (stages p n) (f 0) (f n) := by
  induction n with
  | zero => exact runs_one (f 0)
  | succ n ih => exact (ih fun j hj => h j (by omega)).seq (h n (by omega))

private def splice (s : Store) (b lo hi : ℕ) (v : ℕ → ℕ) : Store :=
  fun j => if b + lo ≤ j ∧ j < b + hi then v (j - b) else s j

private theorem splice_empty (s : Store) (b k : ℕ) (v : ℕ → ℕ) : splice s b k k v = s := by
  funext j
  simp [splice, show ¬(b + k ≤ j ∧ j < b + k) by omega]

private theorem splice_left {s : Store} {b lo hi i : ℕ} {v : ℕ → ℕ} (h : i < b) :
    splice s b lo hi v i = s i := by
  simp [splice, show ¬(b + lo ≤ i ∧ i < b + hi) by omega]

private theorem splice_right {s : Store} {b lo hi i : ℕ} {v : ℕ → ℕ} (h : b + hi ≤ i) :
    splice s b lo hi v i = s i := by
  simp [splice, show ¬(b + lo ≤ i ∧ i < b + hi) by omega]

private theorem splice_fill (s : Store) (b k : ℕ) (v : ℕ → ℕ) :
    put (splice s b 0 k v) (b + k) (v k) = splice s b 0 (k + 1) v := by
  funext i
  by_cases h : i = b + k
  · subst i
    simp [splice, show b + k < b + (k + 1) by omega]
  · have h' : (b ≤ i ∧ i < b + (k + 1)) ↔ (b ≤ i ∧ i < b + k) := by omega
    simp [splice, h, h']

private theorem splice_clear (s : Store) (b k n : ℕ) (v : ℕ → ℕ) :
    put (splice s b k n v) (b + k) (s (b + k)) = splice s b (k + 1) n v := by
  funext i
  by_cases hi : i = b + k
  · subst i
    simp [splice, show ¬b + (k + 1) ≤ b + k by omega]
  · have h' : (b + (k + 1) ≤ i ∧ i < b + n) ↔ (b + k ≤ i ∧ i < b + n) := by omega
    simp [splice, hi, h']

private theorem splice_write (s : Store) (b k : ℕ) (v : ℕ → ℕ) {o : ℕ} (ho : o < b) (r : ℕ) :
    put (splice s b 0 k v) o r = splice (put s o r) b 0 k v := by
  funext i
  by_cases h : i = o
  · subst i
    simp [splice_left ho]
  · simp [splice, h]

private theorem values_ext {n : ℕ} {s t : Store} {xs : Fin n → ℕ}
    (h : ∀ j, s (xs j) = t (xs j)) : values s xs = values t xs := by
  unfold values
  exact congrArg List.Vector.ofFn (funext h)

private theorem values_cons {n : ℕ} (s : Store) (x : ℕ) (xs : Fin n → ℕ) :
    values s (Fin.cons x xs : Fin (n + 1) → ℕ) = s x ::ᵥ values s xs := by
  apply List.Vector.ext
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [values]
  · simp [values]

theorem compile_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
    (hf : Compiles f) (hg : ∀ j, Compiles (g j)) :
    Compiles (fun a => f (List.Vector.ofFn fun j => g j a)) := by
  intro xs o b hx ho hd
  classical
  choose p hp using fun j : Fin n =>
    hg j xs (b + j) (b + n) (fun i => by have := hx i; omega)
      (by have := j.isLt; omega) (fun i => by have := hx i; omega)
  obtain ⟨q, hq⟩ := hf (fun j => b + j) o (b + n)
    (fun j => by have := j.isLt; omega) (by omega) (fun j => by omega)
  let init := fun k => if hk : k < n then p ⟨k, hk⟩ else 1
  let clear := fun k => transfer (b + k) o 0
  refine ⟨stages init n * q * stages clear n, ?_⟩
  intro s hs
  let v := fun k => if hk : k < n then g ⟨k, hk⟩ (values s xs) else 0
  let z := s o + f (List.Vector.ofFn fun j => g j (values s xs))
  have hinit : Exact (stages init n) s (splice s b 0 n v) := by
    have h := exact_stages init (fun k => splice s b 0 k v) n (fun k hk => by
      have hblank : Blank (splice s b 0 k v) (b + n) := fun i hi =>
        (splice_right (by omega)).trans (hs i (by omega))
      have hval : values (splice s b 0 k v) xs = values s xs :=
        values_ext (fun j => splice_left (hx j))
      have hread : splice s b 0 k v (b + k) = 0 :=
        (splice_right le_rfl).trans (hs (b + k) (by omega))
      have hv : v k = g ⟨k, hk⟩ (values s xs) := by simp [v, hk]
      have hcode : init k = p ⟨k, hk⟩ := by simp [init, hk]
      simpa only [hcode, hread, Nat.zero_add, hval, ← hv, splice_fill] using hp ⟨k, hk⟩ _ hblank)
    simpa only [splice_empty] using h
  have hsval : values (splice s b 0 n v) (fun j : Fin n => b + j) =
      List.Vector.ofFn (fun j => g j (values s xs)) := by
    unfold values
    congr 1
    funext j
    have hj := j.isLt
    simp [splice, v, values, hj, show b + j.val < b + n by omega]
  have hq' : Exact q (splice s b 0 n v) (splice (put s o z) b 0 n v) := by
    have hz : Blank (splice s b 0 n v) (b + n) := fun i hi =>
      (splice_right hi).trans (hs i (by omega))
    simpa only [hsval, splice_left ho, ← show z = _ by rfl, splice_write _ _ _ _ ho] using hq _ hz
  have hc : Exact (stages clear n) (splice (put s o z) b 0 n v) (put s o z) := by
    have h := exact_stages clear (fun k => splice (put s o z) b k n v) n (fun k _ => by
      have hzero : put s o z (b + k) = 0 := by
        simp [show b + k ≠ o by omega, hs (b + k) (by omega)]
      have h := exact_clear (splice (put s o z) b k n v) (i := b + k) (j := o) (by omega)
      have he := splice_clear (put s o z) b k n v
      rw [hzero] at he
      simpa only [clear, he] using h)
    simpa only [splice_empty] using h
  exact (hinit.seq hq').seq hc

theorem compile_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Compiles f) (hg : Compiles g) :
    Compiles (fun v : List.Vector ℕ (n + 1) => v.head.rec (f v.tail) fun j a => g (j ::ᵥ a ::ᵥ v.tail)) := by
  intro xs o b hx ho hd
  let tail := fun j : Fin n => xs j.succ
  let args : Fin (n + 2) → ℕ := Fin.cons (b + 1) (Fin.cons (b + 2) tail)
  obtain ⟨p, hp⟩ := hf tail (b + 2) (b + 4) (fun j => by have := hx j.succ; exact Nat.le_trans this (by omega))
    (by omega) (fun j => by have := hx j.succ; exact ne_of_lt (Nat.le_trans this (by omega)))
  have hargs (j : Fin (n + 2)) : args j < b + 3 := by
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => ?_) k) j
    · simp [args]
    · simp [args]
    · simpa [args, tail] using (show xs i.succ < b + 3 by have := hx i.succ; omega)
  obtain ⟨q, hq⟩ := hg args (b + 3) (b + 4) (fun j => by have := hargs j; omega)
    (by omega) (fun j => ne_of_lt (hargs j))
  have hq' : Adds q (fun s => g (recInput b tail s)) (b + 3) (b + 4) := by
    simpa only [args, values_cons, recInput] using hq
  refine ⟨precProgram (xs 0) o b p q, ?_⟩
  simpa only [values, List.Vector.head_ofFn, List.Vector.tail_ofFn, tail, recValues] using
    adds_precProgram (fun i => hx i.succ) (hx 0) ho hp hq'

theorem compile {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : Compiles f := by
  induction h with
  | zero =>
    intro xs o b hx ho hd
    refine ⟨1, fun s _ t => ?_⟩
    simpa only [Nat.add_zero, Function.update_eq_self] using runs_one s t
  | succ =>
    intro xs o b hx ho hd
    refine ⟨copyAdd (xs 0) o b * atom (.inc o), fun s hs => ?_⟩
    let u := put s o (s o + s (xs 0))
    have h1 : Exact (copyAdd (xs 0) o b) s u :=
      exact_copyAdd s (hd 0) (ne_of_lt (hx 0)) (ne_of_lt ho) (hs b le_rfl)
    simpa only [u, values, List.Vector.head_ofFn, Function.update_self, Function.update_idem,
      Nat.add_assoc, Nat.succ_eq_add_one] using h1.seq (exact_inc u o)
  | get j =>
    intro xs o b hx ho hd
    refine ⟨copyAdd (xs j) o b, fun s hs => ?_⟩
    simpa only [values, List.Vector.get_ofFn] using
      exact_copyAdd s (hd j) (ne_of_lt (hx j)) (ne_of_lt ho) (hs b le_rfl)
  | comp _ _ _ hf hg => exact compile_comp hf hg
  | prec _ _ hf hg => exact compile_prec hf hg

theorem evaluator_fragment : ∃ p : Frag ℕ, Adds p (fun s => HaltingSource.checkTime (s 0) (s 1)) 2 3 := by
  simpa [values, List.Vector.head_ofFn, List.Vector.tail_ofFn] using
    compile HaltingSource.compiler_input (fun i : Fin 2 => i.val) 2 3
      (fun i => by have := i.isLt; omega) (by decide) (fun i => by have := i.isLt; omega)

def codeStore (e : ℕ) : Store := fun i => if i = 0 then e else 0

theorem fixed_halting_fragment : ∃ p : Frag ℕ, ∀ e : Nat.Partrec.Code,
    (∃ t, Runs p (codeStore (Encodable.encode e)) t) ↔ (e.eval 0).Dom := by
  obtain ⟨eval, heval⟩ := evaluator_fragment
  refine ⟨(atom (.inc 1)).star * eval * atom (.zero 2), ?_⟩
  intro e
  let s := codeStore (Encodable.encode e)
  let v := fun k => put s 1 k
  have hs (k : ℕ) : Blank (v k) 3 := by
    intro i hi
    simp [v, s, codeStore, show i ≠ 1 by omega, show i ≠ 0 by omega]
  have hGuess (w : Store) : Runs (atom (.inc 1)).star s w ↔ ∃ k : ℕ, w = v k := by
    simp [runs_star, runs_inc_pow, s, v, codeStore]
  have hEval (k : ℕ) : Exact eval (v k)
      (put (v k) 2 (HaltingSource.checkTime (Encodable.encode e) k)) := by
    simpa [v, s, codeStore] using heval (v k) (hs k)
  rw [HaltingSource.checkTime_spec]
  change (∃ t, Runs ((atom (.inc 1)).star * eval * atom (.zero 2)) s t) ↔ _
  simp only [runs_mul, hGuess, runs_zero]
  constructor
  · rintro ⟨t, u, ⟨w, ⟨k, rfl⟩, h⟩, hz, _⟩
    rw [(hEval k u).mp h] at hz
    exact ⟨k, by simpa only [Function.update_self] using hz⟩
  · rintro ⟨k, hk⟩
    let u := put (v k) 2 (HaltingSource.checkTime (Encodable.encode e) k)
    exact ⟨u, u, ⟨v k, ⟨k, rfl⟩, (hEval k u).mpr rfl⟩, by simpa [u] using hk, rfl⟩

end Counter

#print axioms Counter.compile
#print axioms Counter.evaluator_fragment
#print axioms Counter.fixed_halting_fragment
