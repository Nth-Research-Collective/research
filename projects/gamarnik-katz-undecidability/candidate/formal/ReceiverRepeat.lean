import ReceiverFrame

namespace QueueLocal

open Challenge

theorem gathered_add (a : ℕ → List Job) (k j : ℕ) :
    gathered a (k+j) = gathered a k ++ gathered (fun i => a (k+i)) j := by
  induction j with
  | zero => simp [gathered]
  | succ j ih =>
    change gathered a (k+j) ++ a (k+j) =
      gathered a k ++ (gathered (fun i => a (k+i)) j ++ a (k+j))
    rw [ih, List.append_assoc]

theorem gathered_all {C : Job → Prop} {a : ℕ → List Job} (k : ℕ)
    (h : ∀ t < k, ∀ j ∈ a t, C j) : ∀ j ∈ gathered a k, C j := by
  induction k with
  | zero => simp [gathered]
  | succ k ih =>
    intro j hj
    rw [gathered, List.mem_append] at hj
    exact hj.elim (ih (fun t ht => h t (by omega)) j) (h k (by omega) j)

private theorem noBetter_gathered {N : Network} {s c : ℕ} {j : Job} {a : ℕ → List Job}
    (k : ℕ) (h : ∀ t < k, NoBetter N s c j (a t)) : NoBetter N s c j (gathered a k) := by
  induction k with
  | zero => simp [gathered, NoBetter]
  | succ k ih =>
    rw [gathered]
    exact noBetter_append (ih (fun t ht => h t (by omega))) (h k (by omega))

private theorem noBetter_erase {N : Network} {s c : ℕ} {j x : Job} {w : List Job}
    (h : NoBetter N s c j w) : NoBetter N s c j (w.erase x) :=
  fun y hy => h y (List.erase_subset hy)

/-- The state before an interior tick of a slot has the selected job in
service. This tick index is positive because dispatch occurs at tick zero. -/
private theorem old_minimum_slot {N : Network} {s c d : ℕ} {tail : Job}
    (o : EventOrder) (a : ℕ → List Job) (w : List Job) (prev : Job) (t : ℕ)
    (ht : 0 < t) (hlt : t ≤ d) (hd : N.service c = d) (hs : N.station c = s)
    (hm : (c::tail) ∈ w) (hw : NoBetter N s c (c::tail) w) (ha : NoBetter N s c (c::tail) (a 0)) :
    feed N s o a (w,[⟨s,prev,1⟩]) t =
      (w.erase (c::tail) ++ gathered a t,[⟨s,c::tail,d-(t-1)⟩]) := by
  have hfirst : feed N s o a (w,[⟨s,prev,1⟩]) 1 =
      (w.erase (c::tail) ++ a 0,[⟨s,c::tail,d⟩]) := by
    simpa only [feed, hd] using tick_start_old_minimum o hs (by rfl) hm hw ha
  have hsplit := feed_add N s o a (w,[⟨s,prev,1⟩]) 1 (t-1)
  have hg := gathered_add a 1 (t-1)
  have hb := feed_busy N s o (fun i => a (1+i)) (w.erase (c::tail) ++ a 0)
    (c::tail) d (t-1) (by omega)
  rw [show 1+(t-1) = t by omega, hfirst, hb] at hsplit
  rw [show 1+(t-1) = t by omega] at hg
  have hg1 : gathered a 1 = a 0 := by simp [gathered]
  simpa only [hg, hg1, List.append_assoc] using hsplit

/-- Reserve `n` old copies of a minimum class and run `n` full slots.
New jobs may arrive in any order if none can preempt the reserved class.
The final service still has residual one before the boundary tick. -/
theorem serve_old_minimum {N : Network} {s c d : ℕ} {tail : Job}
    (o : EventOrder) (a : ℕ → List Job) (w : List Job) (prev : Job) (n : ℕ)
    (hd : N.service c = d) (hpos : 0 < d) (hs : N.station c = s)
    (hstock : n ≤ w.count (c::tail)) (hw : NoBetter N s c (c::tail) w)
    (ha : ∀ t < n*d, NoBetter N s c (c::tail) (a t)) :
    ∃ wf : List Job,
      feed N s o a (w,[⟨s,prev,1⟩]) (n*d) = (wf,[⟨s,if n = 0 then prev else c::tail,1⟩]) ∧
      (∀ j, wf.count j = w.count j + (gathered a (n*d)).count j - (if j = c::tail then n else 0)) ∧
      ∀ t, 0 < t → t ≤ n*d → ∃ u r, feed N s o a (w,[⟨s,prev,1⟩]) t = (u,[⟨s,c::tail,r⟩]) := by
  induction n generalizing a w prev with
  | zero =>
    refine ⟨w, by simp [feed], by simp [gathered], ?_⟩
    intro t ht hle
    simp at hle
    omega
  | succ n ih =>
    let j := c::tail
    let w1 := w.erase j ++ gathered a d
    have hsize : d ≤ n.succ*d := by rw [Nat.succ_mul]; omega
    have hm : j ∈ w := List.count_pos_iff.mp (by change 0 < w.count (c::tail); omega)
    have hslot (t : ℕ) (ht : 0 < t) (hle : t ≤ d) :=
      old_minimum_slot o a w prev t ht hle hd hs hm hw (ha 0 (Nat.lt_of_lt_of_le hpos hsize))
    have hfirst : feed N s o a (w,[⟨s,prev,1⟩]) d = (w1,[⟨s,j,1⟩]) := by
      have hb := hslot d hpos le_rfl
      rw [show d-(d-1) = 1 by omega] at hb
      exact hb
    have hstock1 : n ≤ w1.count j := by
      simp only [w1, List.count_append, List.count_erase_self]
      change n+1 ≤ w.count j at hstock
      omega
    have hn1 : NoBetter N s c j w1 :=
      noBetter_append (noBetter_erase hw)
        (noBetter_gathered d (fun t ht => ha t (Nat.lt_of_lt_of_le ht hsize)))
    have ha1 (t) (ht : t < n*d) : NoBetter N s c j (a (d+t)) :=
      ha _ (by rw [Nat.succ_mul]; omega)
    obtain ⟨wf,hf,hcounts,hbusy⟩ := ih (fun t => a (d+t)) w1 j hstock1 hn1 ha1
    have htime : n.succ*d = d+n*d := by rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨wf, ?_, ?_, ?_⟩
    · rw [htime, feed_add, hfirst, hf]
      simp [j]
    · intro x
      rw [htime, gathered_add, hcounts]
      by_cases hx : x = j
      · subst x
        simp only [w1, j, List.count_append, List.count_erase_self, if_true]
        change n+1 ≤ w.count (c::tail) at hstock
        omega
      · have hx' : x ≠ c::tail := hx
        simp [w1, j, hx', Nat.add_assoc]
    · intro t ht htle
      by_cases htd : t ≤ d
      · exact ⟨_, _, hslot t ht htd⟩
      · rw [htime] at htle
        obtain ⟨u,r,he⟩ := hbusy (t-d) (by omega) (by omega)
        rw [show t = d+(t-d) by omega, feed_add, hfirst, he]
        exact ⟨u,r,rfl⟩

#print axioms serve_old_minimum

end QueueLocal
