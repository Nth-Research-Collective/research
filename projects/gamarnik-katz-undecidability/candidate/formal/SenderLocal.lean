import DispatchLocal

namespace QueueLocal

open Challenge

/-- Use the frozen tick for a block with no local arrivals. -/
def silent (N : Network) (s : ℕ) (o : EventOrder) : ℕ → Queues → Queues
  | 0, z => z
  | k+1, z => tickLocal N s o (silent N s o k z) []

theorem silent_add (N : Network) (s : ℕ) (o : EventOrder) (a b : ℕ) (z : Queues) :
    silent N s o (a+b) z = silent N s o b (silent N s o a z) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun u => tickLocal N s o u []) ih

theorem tick_busy (N : Network) (s : ℕ) (o : EventOrder) (w newcomers : List Job)
    (j : Job) (r : ℕ) (hr : 1 < r) :
    tickLocal N s o (w, [⟨s,j,r⟩]) newcomers = (w ++ newcomers, [⟨s,j,r-1⟩]) := by
  cases o <;> simp [tickLocal, advance, hr, fireLocal]

theorem silent_busy (N : Network) (s : ℕ) (o : EventOrder) (w : List Job)
    (j : Job) (r k : ℕ) (hk : k < r) :
    silent N s o k (w, [⟨s,j,r⟩]) = (w, [⟨s,j,r-k⟩]) := by
  induction k with
  | zero => simp [silent]
  | succ k ih =>
    have hr : 1 < r-k := by omega
    have he : r-k-1 = r-(k+1) := by omega
    rw [silent, ih (by omega), tick_busy _ _ _ _ _ _ _ hr, he, List.append_nil]

theorem silent_idle (N : Network) (s : ℕ) (o : EventOrder) (k : ℕ) :
    silent N s o k ([], []) = ([], []) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [silent, ih]; cases o <;> rfl

/-- An isolated service leaves the station empty on its last tick. -/
theorem silent_finish (N : Network) (s : ℕ) (o : EventOrder) (j : Job) (r : ℕ) (hr : 0 < r) :
    silent N s o r ([], [⟨s,j,r⟩]) = ([], []) := by
  have h := silent_busy N s o [] j r (r-1) (by omega)
  rw [show r - (r-1) = 1 by omega] at h
  nth_rw 1 [show r = (r-1)+1 by omega]
  rw [silent, h]
  cases o <;> rfl

section Pair

variable (N : Network) (s p l : ℕ) (Ptail Ltail : Job)

local notation "P" => (p :: Ptail)
local notation "L" => (l :: Ltail)

private theorem admit_low_acc (n : ℕ) (b : ℕ) (j : Job)
    (hls : N.station l = s) (hbl : b ≤ l) :
    (List.replicate n L).foldl (fun best job => match job with
      | [] => best
      | c :: _ => if N.station c = s then
          match best with
          | none => some (c, job)
          | some (d, _) => if c < d then some (c, job) else best
        else best) (some (b, j)) = some (b, j) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, hls, Nat.not_lt.mpr hbl] using ih

private theorem admit_low (n : ℕ) (hls : N.station l = s) :
    admit N s (L :: List.replicate n L) = some (l,L) := by
  unfold admit
  rw [List.foldl_cons]
  change List.foldl _ (if N.station l = s then some (l,L) else none) _ = _
  rw [if_pos hls]
  exact admit_low_acc N s l Ltail n l L hls (Nat.le_refl l)

private theorem admit_high (n : ℕ) (hls : N.station l = s) (hps : N.station p = s)
    (hpl : p < l) : admit N s (List.replicate n L ++ [P]) = some (p,P) := by
  cases n with
  | zero => simp [admit, hps]
  | succ n =>
    have h := admit_low N s l Ltail n hls
    rw [List.replicate_succ, admit, List.foldl_append, ← admit, h]
    simp [hps, hpl]

private theorem erase_high (n : ℕ) (hpl : p < l) :
    (List.replicate n L ++ [P]).erase P = List.replicate n L := by
  have hne : L ≠ P := by intro h; cases h; omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.erase_cons_tail (by simpa using hne), ih]

theorem tick_release_idle (o : EventOrder) (hps : N.station p = s) :
    tickLocal N s o ([], []) [P] = ([], [⟨s,P,N.service p⟩]) := by
  cases o <;> simp [tickLocal, advance, fireLocal, admit, hps]

/-- At a low completion, a fresh high job starts unless an old low starts
    first. The queue records the high job during that extra low service. -/
theorem tick_release_at_low_completion (o : EventOrder) (n : ℕ)
    (hls : N.station l = s) (hps : N.station p = s) (hpl : p < l) :
    tickLocal N s o (List.replicate n L, [⟨s,L,1⟩]) [P] =
      match o, n with
      | .oldWaitersFirst, k+1 => (List.replicate k L ++ [P], [⟨s,L,N.service l⟩])
      | _, _ => (List.replicate n L, [⟨s,P,N.service p⟩]) := by
  cases o with
  | arrivalsFirst =>
    simp [tickLocal, advance, fireLocal, admit_high N s p l Ptail Ltail n hls hps hpl,
      erase_high p l Ptail Ltail n hpl]
  | oldWaitersFirst =>
    cases n with
    | zero => simp [tickLocal, advance, fireLocal, admit, hps]
    | succ n =>
      simp [tickLocal, advance, fireLocal, List.replicate_succ, admit_low N s l Ltail n hls]

/-- When high is already waiting, either order selects it at completion. -/
theorem tick_queued_high (o : EventOrder) (n : ℕ)
    (hls : N.station l = s) (hps : N.station p = s) (hpl : p < l) :
    tickLocal N s o (List.replicate n L ++ [P], [⟨s,L,1⟩]) [] =
      (List.replicate n L, [⟨s,P,N.service p⟩]) := by
  cases o <;>
    simp [tickLocal, advance, fireLocal, admit_high N s p l Ptail Ltail n hls hps hpl,
      erase_high p l Ptail Ltail n hpl]

/-- Pass through the last tick of the active low service. The high job
    is already waiting, so this block cannot start another low job. -/
theorem silent_queued_high (o : EventOrder) (n r : ℕ) (hr : 0 < r)
    (hls : N.station l = s) (hps : N.station p = s) (hpl : p < l) :
    silent N s o r (List.replicate n L ++ [P], [⟨s,L,r⟩]) =
      (List.replicate n L, [⟨s,P,N.service p⟩]) := by
  have h := silent_busy N s o (List.replicate n L ++ [P]) L r (r-1) (by omega)
  have hz : r - (r-1) = 1 := by omega
  rw [hz] at h
  nth_rw 1 [show r = r-1+1 by omega]
  rw [silent, h]
  exact tick_queued_high N s p l Ptail Ltail o n hls hps hpl

/-- Exact delay from a P release when a unit-residual L completes.
    The two orders differ only if an old low job is available. -/
theorem release_tie_delay (o : EventOrder) (n : ℕ) (he : 0 < N.service l)
    (hls : N.station l = s) (hps : N.station p = s) (hpl : p < l) :
    let delay := match o, n with
      | .oldWaitersFirst, _+1 => N.service l
      | _, _ => 0
    delay ≤ N.service l ∧
    silent N s o delay (tickLocal N s o (List.replicate n L, [⟨s,L,1⟩]) [P]) =
      (List.replicate (n - if delay = 0 then 0 else 1) L, [⟨s,P,N.service p⟩]) := by
  rw [tick_release_at_low_completion N s p l Ptail Ltail o n hls hps hpl]
  cases o <;> cases n <;> simp [silent, Nat.ne_of_gt he]
  exact silent_queued_high N s p l Ptail Ltail _ _ _ he hls hps hpl

/-- Off the tie, P waits only for the residual left after its arrival tick. -/
theorem release_busy_delay (o : EventOrder) (n r : ℕ) (hr : 1 < r) (hle : r ≤ N.service l)
    (hls : N.station l = s) (hps : N.station p = s) (hpl : p < l) :
    r-1 < N.service l ∧
    silent N s o (r-1) (tickLocal N s o (List.replicate n L, [⟨s,L,r⟩]) [P]) =
      (List.replicate n L, [⟨s,P,N.service p⟩]) := by
  refine ⟨by omega, ?_⟩
  rw [tick_busy _ _ _ _ _ _ _ hr]
  exact silent_queued_high N s p l Ptail Ltail o n (r-1) (by omega) hls hps hpl

private theorem tick_low_next (o : EventOrder) (n : ℕ) (hls : N.station l = s) :
    tickLocal N s o (List.replicate n L, [⟨s,L,1⟩]) [] =
      match n with
      | 0 => ([], [])
      | k+1 => (List.replicate k L, [⟨s,L,N.service l⟩]) := by
  cases n with
  | zero => cases o <;> rfl
  | succ n =>
    cases o <;>
      simp [tickLocal, advance, fireLocal, List.replicate_succ, admit_low N s l Ltail n hls]

/-- Work off the active low job with residual r and n waiting copies.
    There are no further arrivals. -/
theorem drain_low (o : EventOrder) (n r : ℕ) (hr : 0 < r) (he : 0 < N.service l)
    (hls : N.station l = s) :
    silent N s o (r + n * N.service l) (List.replicate n L, [⟨s,L,r⟩]) = ([], []) := by
  have first (k z : ℕ) (hz : 0 < z) :
      silent N s o z (List.replicate k L, [⟨s,L,z⟩]) =
        match k with
        | 0 => ([], [])
        | a+1 => (List.replicate a L, [⟨s,L,N.service l⟩]) := by
    have h := silent_busy N s o (List.replicate k L) L z (z-1) (by omega)
    rw [show z - (z-1) = 1 by omega] at h
    nth_rw 1 [show z = (z-1)+1 by omega]
    rw [silent, h]
    exact tick_low_next N s l Ltail o k hls
  induction n generalizing r with
  | zero => simpa using first 0 r hr
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm r, Nat.add_assoc, silent_add, first (n+1) r hr]
    exact ih (N.service l) he

/-- The new frame can enqueue jobs at the boundary. They cannot change
    the exact P residual if P is still active. -/
theorem terminal_boundary (o : EventOrder) (b : ℕ) (newcomers : List Job)
    (hb : 0 < b) (hbp : b < N.service p) (hps : N.station p = s) :
    tickLocal N s o (silent N s o (b-1) (tickLocal N s o ([], []) [P])) newcomers =
      (newcomers, [⟨s,P,N.service p-b⟩]) := by
  rw [tick_release_idle N s p Ptail o hps, silent_busy _ _ _ _ _ _ _ (by omega)]
  rw [tick_busy _ _ _ _ _ _ _ (by omega), List.nil_append, show N.service p-(b-1)-1 = N.service p-b by omega]

/-- In a one-frame run, all low jobs are gone by the release at offset
    1/2. The carried P clears before the final P release. At the end of
    the frame the final P has received exactly q units. -/
theorem terminal_first_frame (o : EventOrder) (e q n : ℕ) (newcomers : List Job)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hn : n ≤ 2)
    (hl : N.service l = e) (hp : N.service p = 500*e)
    (hls : N.station l = s) (hps : N.station p = s) :
    let initial := (List.replicate n L, [⟨s,L,e⟩])
    let afterHalf := tickLocal N s o (silent N s o (50*e-1) initial) [P]
    let afterFinal := tickLocal N s o (silent N s o ((900-100*q)*e-50*e-1) afterHalf) [P]
    tickLocal N s o (silent N s o (100*q*e-1) afterFinal) newcomers =
      (newcomers, [⟨s,P,(500-100*q)*e⟩]) := by
  dsimp only
  obtain ⟨hq1, hq3⟩ := hq
  have hfirst : silent N s o (50*e-1) (List.replicate n L, [⟨s,L,e⟩]) = ([],[]) := by
    have hfit : e+n*e ≤ 50*e-1 := by
      have h := Nat.mul_le_mul_right e hn
      omega
    rw [← Nat.add_sub_of_le hfit, silent_add, ← hl]
    rw [drain_low N s l Ltail o n _ (hl ▸ he) (hl ▸ he) hls]
    exact silent_idle N s o _
  rw [hfirst, tick_release_idle N s p Ptail o hps]
  have hfit : N.service p ≤ (900-100*q)*e-50*e-1 := by
    rw [hp]
    interval_cases q <;> simp <;> omega
  rw [← Nat.add_sub_of_le hfit, silent_add, silent_finish _ _ _ _ _ (by omega), silent_idle]
  have hb : 0 < 100*q*e := Nat.mul_pos (by omega) he
  have hbp : 100*q*e < N.service p := hp ▸ Nat.mul_lt_mul_of_pos_right (by omega) he
  rw [terminal_boundary N s p Ptail o _ newcomers hb hbp hps, hp, Nat.sub_mul]

/-- In a later final frame the last L starts at tick `(700-100*q)*e+d`.
    The final P release is at tick `(900-100*q)*e`. The gap is `200*e-d`. -/
theorem terminal_later_frame (o : EventOrder) (e q d : ℕ) (newcomers : List Job)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : d ≤ e)
    (hl : N.service l = e) (hp : N.service p = 500*e) (hps : N.station p = s) :
    let afterFinal := tickLocal N s o (silent N s o (200*e-d-1) ([], [⟨s,L,e⟩])) [P]
    tickLocal N s o (silent N s o (100*q*e-1) afterFinal) newcomers =
      (newcomers, [⟨s,P,(500-100*q)*e⟩]) := by
  dsimp only
  obtain ⟨hq1, hq3⟩ := hq
  have hfit : e ≤ 200*e-d-1 := by omega
  rw [← Nat.add_sub_of_le hfit, silent_add, silent_finish _ _ _ _ _ he, silent_idle]
  have hb : 0 < 100*q*e := Nat.mul_pos (by omega) he
  have hbp : 100*q*e < N.service p := hp ▸ Nat.mul_lt_mul_of_pos_right (by omega) he
  rw [terminal_boundary N s p Ptail o _ newcomers hb hbp hps, hp, Nat.sub_mul]

end Pair

-- In this control e = 1. The tied release under the old-waiters order
-- starts P one tick late, so replacing its boundary residual by 3 is false.
private def smallSender : Network := (1, [(0,5), (0,1)], [])

example :
    silent smallSender 0 .arrivalsFirst 2
      (tickLocal smallSender 0 .arrivalsFirst ([[1]], [⟨0,[1],1⟩]) [[0]]) =
    ([[1]], [⟨0,[0],3⟩]) := by decide

example :
    silent smallSender 0 .oldWaitersFirst 2
      (tickLocal smallSender 0 .oldWaitersFirst ([[1]], [⟨0,[1],1⟩]) [[0]]) =
    ([], [⟨0,[0],4⟩]) := by decide

#print axioms release_tie_delay
#print axioms release_busy_delay
#print axioms terminal_first_frame
#print axioms terminal_later_frame

end QueueLocal
