import Reachable

namespace QueueLocal

open Challenge

def belongs (N : Network) (s : ℕ) (j : Job) : Bool :=
  j.head?.any fun c => N.station c == s

def waitingAt (N : Network) (s : ℕ) (w : List Job) : List Job :=
  w.filter (belongs N s)

private def offer (N : Network) (s : ℕ) (b : Option (ℕ × Job)) (j : Job) :
    Option (ℕ × Job) := match j with
  | [] => b
  | c :: _ => if N.station c = s then
      match b with
      | none => some (c, j)
      | some (d, _) => if c < d then some (c, j) else b
    else b

private theorem offer_other (N : Network) (s : ℕ) (b : Option (ℕ × Job)) (j : Job)
    (h : belongs N s j = false) : offer N s b j = b := by
  cases j with
  | nil => rfl
  | cons c t =>
    have hn : N.station c ≠ s := by simpa [belongs] using h
    simp [offer, hn]

/-- The frozen admission decision depends only on the ordered local queue. -/
theorem admit_projection (N : Network) (s : ℕ) (w : List Job) :
    admit N s w = admit N s (waitingAt N s w) := by
  change w.foldl (offer N s) none = (w.filter (belongs N s)).foldl (offer N s) none
  rw [List.foldl_filter]
  suffices ∀ b, w.foldl (offer N s) b =
      w.foldl (fun a j => if belongs N s j then offer N s a j else a) b from this none
  induction w with
  | nil => intro b; rfl
  | cons j w ih =>
    intro b
    simp only [List.foldl_cons]
    cases h : belongs N s j with
    | true => simpa only [h, if_true, Bool.true_eq] using ih (offer N s b j)
    | false =>
      rw [offer_other N s b j h]
      simpa only [h, Bool.false_eq_true, if_false] using ih b

theorem admit_local (N : Network) (s : ℕ) (w : List Job) (v : ℕ × Job)
    (h : admit N s w = some v) : belongs N s v.2 = true := by
  rw [admit_projection] at h
  exact (List.mem_filter.mp (Semidecision.admit_mem _ _ _ _ h)).2

theorem waitingAt_erase_other (N : Network) (s : ℕ) (w : List Job) (j : Job)
    (h : belongs N s j = false) : waitingAt N s (w.erase j) = waitingAt N s w := by
  unfold waitingAt
  rw [← List.erase_filter]
  apply List.erase_of_not_mem
  simp [h]

theorem waitingAt_erase_local (N : Network) (s : ℕ) (w : List Job) (j : Job) :
    waitingAt N s (w.erase j) = (waitingAt N s w).erase j := by
  unfold waitingAt
  exact List.erase_filter.symm

#print axioms admit_local
#print axioms waitingAt_erase_other

end QueueLocal
