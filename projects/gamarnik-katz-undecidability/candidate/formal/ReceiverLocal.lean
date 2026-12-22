import CounterStock

namespace QueueLocal

open Challenge

/-- No eligible job outranks `c`. An eligible job of rank `c` must be
the same route suffix as `j`. This retains the job that dispatch erases. -/
def NoBetter (N : Network) (s c : ℕ) (j : Job) (w : List Job) : Prop :=
  ∀ x ∈ w, ∀ d tail, x = d :: tail → N.station d = s →
    c ≤ d ∧ (d = c → x = j)

theorem noBetter_append {N : Network} {s c : ℕ} {j : Job} {w a : List Job}
    (hw : NoBetter N s c j w) (ha : NoBetter N s c j a) :
    NoBetter N s c j (w ++ a) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hw x hx
  · exact ha x hx

private def offer (N : Network) (s : ℕ) (b : Option (ℕ × Job)) (job : Job) :
    Option (ℕ × Job) :=
  match job with
  | [] => b
  | c :: _ =>
    if N.station c = s then
      match b with
      | none => some (c, job)
      | some (d, _) => if c < d then some (c, job) else b
    else b

private def Safe (c : ℕ) (j : Job) (b : Option (ℕ × Job)) : Prop :=
  ∀ d x, b = some (d, x) → c ≤ d ∧ (d = c → x = j)

private theorem safe_offer {N : Network} {s c : ℕ} {j x : Job}
    {b : Option (ℕ × Job)} (hb : Safe c j b) (hx : NoBetter N s c j [x]) :
    Safe c j (offer N s b x) := by
  cases x with
  | nil => exact hb
  | cons d tail =>
    by_cases hd : N.station d = s
    · have hnew : Safe c j (some (d, d :: tail)) := by
        intro k y he
        cases he
        exact hx _ (by simp) _ _ rfl hd
      cases b with
      | none => simpa [offer, hd] using hnew
      | some v =>
        rcases v with ⟨k, y⟩
        by_cases hdk : d < k
        · simpa [offer, hd, hdk] using hnew
        · simpa [offer, hd, hdk] using hb
    · simpa [offer, hd] using hb

private theorem safe_fold {N : Network} {s c : ℕ} {j : Job} {w : List Job}
    {b : Option (ℕ × Job)} (hb : Safe c j b) (hw : NoBetter N s c j w) :
    Safe c j (w.foldl (offer N s) b) := by
  induction w generalizing b with
  | nil => exact hb
  | cons x w ih =>
    apply ih (safe_offer hb ?_) (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    intro y hy
    have h : y = x := by simpa using hy
    subst y
    exact hw _ (by simp)

private theorem fold_keeps {N : Network} {s c : ℕ} {j : Job} {w : List Job}
    (hw : NoBetter N s c j w) : w.foldl (offer N s) (some (c,j)) = some (c,j) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldl_cons]
    have h : offer N s (some (c,j)) x = some (c,j) := by
      cases x with
      | nil => rfl
      | cons d tail =>
        by_cases hd : N.station d = s
        · have hc := (hw (d :: tail) (by simp) d tail rfl hd).1
          simp [offer, hd, Nat.not_lt.mpr hc]
        · simp [offer, hd]
    rw [h]
    exact ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))

theorem admit_old_minimum {N : Network} {s c : ℕ} {tail : Job} {w : List Job}
    (hs : N.station c = s) (hj : (c :: tail) ∈ w)
    (hw : NoBetter N s c (c :: tail) w) :
    admit N s w = some (c, c :: tail) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hj
  change (a ++ (c :: tail) :: b).foldl (offer N s) none = _
  rw [List.foldl_append, List.foldl_cons]
  have ha : NoBetter N s c (c :: tail) a :=
    fun x hx => hw x (List.mem_append_left _ hx)
  have hsafe := safe_fold (b := none) (by simp [Safe]) ha
  have h : offer N s (a.foldl (offer N s) none) (c :: tail) =
      some (c, c :: tail) := by
    cases he : a.foldl (offer N s) none with
    | none => simp [offer, hs]
    | some v =>
      rcases v with ⟨d, x⟩
      obtain ⟨hcd, hx⟩ := hsafe d x he
      rcases Nat.eq_or_lt_of_le hcd with hcd | hcd
      · subst d
        rw [hx rfl]
        simp [offer, hs]
      · simp [offer, hs, hcd]
  rw [h]
  exact fold_keeps (fun x hx => hw x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))

/-- Start an old minimum after any previous service ends. Arrivals at this
tick can include copies of the same job. In both orders one copy is removed
from the old queue, which keeps the exact FIFO order of the other jobs. -/
theorem tick_start_old_minimum {N : Network} {s c : ℕ} {tail : Job}
    {w a : List Job} {v : List Service} (o : EventOrder) (hs : N.station c = s)
    (hend : advance v = []) (hj : (c :: tail) ∈ w)
    (hw : NoBetter N s c (c :: tail) w) (ha : NoBetter N s c (c :: tail) a) :
    tickLocal N s o (w, v) a = (w.erase (c :: tail) ++ a, [⟨s,c :: tail,N.service c⟩]) := by
  have hold := admit_old_minimum hs hj hw
  have hboth := admit_old_minimum hs (List.mem_append_left a hj) (noBetter_append hw ha)
  have he : (w ++ a).erase (c :: tail) = w.erase (c :: tail) ++ a := by
    exact List.erase_append_left a hj
  cases o with
  | arrivalsFirst => simp [tickLocal, hend, fireLocal, hboth, he]
  | oldWaitersFirst => simp [tickLocal, hend, fireLocal, hold]

/-- Feed the station one ordered arrival list per tick. `k = 0` means that
no new tick has run. Index `0` gives the arrivals at the next tick. -/
def feed (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job) (z : Queues) :
    ℕ → Queues
  | 0 => z
  | k+1 => tickLocal N s o (feed N s o a z k) (a k)

def gathered (a : ℕ → List Job) : ℕ → List Job
  | 0 => []
  | k+1 => gathered a k ++ a k

theorem feed_add (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job)
    (z : Queues) (k l : ℕ) :
    feed N s o a z (k+l) = feed N s o (fun i => a (k+i)) (feed N s o a z k) l := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg (fun u => tickLocal N s o u (a (k+l))) ih

/-- Before completion, arrivals wait and cannot change the residual. -/
theorem feed_busy (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job)
    (w : List Job) (j : Job) (r k : ℕ) (hk : k < r) :
    feed N s o a (w, [⟨s,j,r⟩]) k = (w ++ gathered a k, [⟨s,j,r-k⟩]) := by
  induction k with
  | zero => simp [feed, gathered]
  | succ k ih =>
    have hr : 1 < r-k := by omega
    rw [feed, ih (by omega), tick_busy _ _ _ _ _ _ _ hr, gathered, List.append_assoc]
    congr 3

/-- A dispatch at completion can use all arrivals before that tick. The
arrival list at completion alone cannot provide the old minimum. -/
theorem feed_start_next (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job)
    (w : List Job) (j : Job) (r : ℕ) (hr : 0 < r) (c : ℕ) (tail : Job)
    (hs : N.station c = s)
    (hwaiting : (c :: tail) ∈ w ++ gathered a (r-1))
    (hw : NoBetter N s c (c :: tail) (w ++ gathered a (r-1)))
    (ha : NoBetter N s c (c :: tail) (a (r-1))) :
    feed N s o a (w, [⟨s,j,r⟩]) r =
      ((w ++ gathered a (r-1)).erase (c :: tail) ++ a (r-1), [⟨s,c :: tail,N.service c⟩]) := by
  have hb := feed_busy N s o a w j r (r-1) (by omega)
  rw [show r - (r-1) = 1 by omega] at hb
  have hstep : feed N s o a (w, [⟨s,j,r⟩]) r =
      tickLocal N s o (feed N s o a (w, [⟨s,j,r⟩]) (r-1)) (a (r-1)) := by
    exact congrArg (feed N s o a (w, [⟨s,j,r⟩])) (show r = (r-1)+1 by omega)
  rw [hstep, hb]
  exact tick_start_old_minimum o hs rfl hwaiting hw ha

-- Changing the order of distinct route suffixes with the same rank can
-- change the dispatched job. Compare this with arbitrary order above.
private def suffixControl : Network := (1, [(0,1), (1,1), (1,1)], [])

example : admit suffixControl 0 [[0,1], [0,2]] = some (0,[0,1]) := by decide +kernel
example : admit suffixControl 0 [[0,2], [0,1]] = some (0,[0,2]) := by decide +kernel

#print axioms admit_old_minimum
#print axioms tick_start_old_minimum
#print axioms feed_start_next

end QueueLocal
