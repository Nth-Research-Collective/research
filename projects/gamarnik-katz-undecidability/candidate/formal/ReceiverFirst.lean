import ReceiverRepeat

namespace QueueLocal

open Challenge

theorem first_receiver_duration (mode e : ℕ) (hm : mode ≤ 5) :
    (5-mode)*e + 4*e + mode*e = 9*e := by
  rw [← Nat.add_mul, ← Nat.add_mul]
  congr 1
  omega

section First

variable {N : Network} {s p q h l : ℕ} {lt : Job}
local notation "P" => ([p] : Job)
local notation "Q" => ([q] : Job)
local notation "H" => ([h] : Job)
local notation "L" => (l::lt)

private theorem data_minimum {c : ℕ} {j : Job} {w : List Job}
    (hw : DataJobs H L w) (hh : c ≤ h) (hl : c < l)
    (he : h = c → H = j) : NoBetter N s c j w := by
  intro x hx b tail hb _
  rcases hw x hx with rfl | rfl
  · cases hb
    exact ⟨hh, he⟩
  · cases hb
    exact ⟨hl.le, by omega⟩

private theorem two_Q_minimum {w d : List Job} (hw : w.Perm (Q::Q::d))
    (hd : NoBetter N s q Q d) : NoBetter N s q Q w := by
  intro x hx b tail hb hbs
  have hm := hw.mem_iff.mp hx
  rcases List.mem_cons.mp hm with rfl | hm
  · cases hb
    exact ⟨le_rfl, fun _ => rfl⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · cases hb
    exact ⟨le_rfl, fun _ => rfl⟩
  exact hd x hm b tail hb hbs

/-- The receiver consumes carried P, both queued Qs, and `mode` H jobs.
The tape supplies all Qs before the P completion and enough old Hs before
the first H dispatch. At the end, H has residual one, and no L has started.
The residual of carried P at the pre-tick cut is `r+1`, not `r`. -/
theorem receiver_first_frame (o : EventOrder) (a : ℕ → List Job) (d : List Job)
    (r e mode : ℕ) (he : 0 < e) (hm : 0 < mode)
    (horder : q < h ∧ h < l) (hstation : N.station q = s ∧ N.station h = s)
    (hsvc : N.service q = 2*e ∧ N.service h = e)
    (hctrl : (gathered a r).Perm (Q::Q::d)) (hd : DataJobs H L d)
    (hdata : ∀ t, r ≤ t → t < r+4*e+mode*e → DataJobs H L (a t))
    (hEnough : mode ≤ (d ++ gathered (fun i => a (r+i)) (4*e)).count H) :
    let initial : Queues := ([],[⟨s,P,r+1⟩])
    let arrivals := d ++ gathered (fun i => a (r+i)) (4*e) ++
      gathered (fun i => a (r+4*e+i)) (mode*e)
    ∃ wf : List Job,
      feed N s o a initial (r+4*e+mode*e) = (wf,[⟨s,H,1⟩]) ∧
      DataJobs H L wf ∧ wf.count H = arrivals.count H - mode ∧ wf.count L = arrivals.count L ∧
      ∀ t ≤ r+4*e+mode*e, completed s (feed N s o a initial t).2 = none := by
  dsimp only
  obtain ⟨hqh,hhl⟩ := horder
  obtain ⟨hqs,hhs⟩ := hstation
  obtain ⟨hqS,hhS⟩ := hsvc
  let z : Queues := ([],[⟨s,P,r+1⟩])
  let aq := fun i => a (r+i)
  let ah := fun i => a (r+4*e+i)
  let dq := d ++ gathered aq (4*e)
  have hP : feed N s o a z r = (gathered a r,[⟨s,P,1⟩]) := by
    dsimp only [z]
    rw [feed_busy N s o a [] P (r+1) r (by omega), show r+1-r = 1 by omega, List.nil_append]
  have hQ {w} (hData : DataJobs H L w) : NoBetter N s q Q w :=
    data_minimum hData hqh.le (by omega) (by omega)
  have hH {w} (hData : DataJobs H L w) : NoBetter N s h H w :=
    data_minimum hData le_rfl hhl (fun _ => rfl)
  have hcQ : 2 ≤ (gathered a r).count Q := by
    rw [hctrl.count_eq Q]
    simp
  have hra : ∀ t < 2*(2*e), NoBetter N s q Q (aq t) := by
    intro t ht
    exact hQ (hdata (r+t) (by omega) (by omega))
  obtain ⟨wQ,atQ,cQ,bQ⟩ := serve_old_minimum o aq (gathered a r) P 2 hqS (by omega) hqs
    hcQ (two_Q_minimum hctrl (hQ hd)) hra
  have h2 : 2*(2*e) = 4*e := by omega
  rw [h2] at atQ cQ bQ
  have hQEnd : feed N s o a z (r+4*e) = (wQ,[⟨s,Q,1⟩]) := by
    rw [feed_add, hP]
    simpa [aq] using atQ
  have hdq : DataJobs H L dq := hd.append (gathered_all (4*e) (fun i hi =>
    hdata (r+i) (by omega) (by omega)))
  have pq : wQ.Perm dq := by
    apply List.perm_iff_count.mpr
    intro j
    rw [cQ j, hctrl.count_eq j]
    by_cases hj : j = Q
    · subst j
      simp [dq]
      omega
    · simp [dq, hj, Ne.symm hj]
  have hwQ : DataJobs H L wQ := fun x hx => hdq x (pq.mem_iff.mp hx)
  have hstock : mode ≤ wQ.count H := by simpa only [pq.count_eq H, dq, aq] using hEnough
  obtain ⟨wf,atH,cH,bH⟩ := serve_old_minimum o ah wQ Q mode hhS he hhs hstock (hH hwQ)
    (fun t ht => hH (hdata (r+4*e+t) (by omega) (by omega)))
  have hadd : DataJobs H L (gathered ah (mode*e)) := gathered_all (mode*e)
    (fun i hi => hdata (r+4*e+i) (by omega) (by omega))
  refine ⟨wf, ?_, ?_, ?_, ?_, ?_⟩
  · change feed N s o a z (r+4*e+mode*e) = _
    rw [feed_add, hQEnd]
    simpa [ah, Nat.ne_of_gt hm] using atH
  · intro j hj
    by_contra hn
    have hnq : j ∉ wQ := fun hj => hn (hwQ j hj)
    have hna : j ∉ gathered ah (mode*e) := fun hj => hn (hadd j hj)
    have hh := List.count_pos_iff.mpr hj
    rw [cH j, List.count_eq_zero_of_not_mem hnq, List.count_eq_zero_of_not_mem hna] at hh
    omega
  · rw [cH H, pq.count_eq H]
    simp [dq, aq, ah]
    omega
  · have hne : L ≠ H := by intro hEq; cases hEq; omega
    rw [cH L, pq.count_eq L]
    simp only [if_neg hne, Nat.sub_zero, List.count_append, dq, aq, ah]
  · intro t ht
    change completed s (feed N s o a z t).2 = none
    by_cases htr : t ≤ r
    · dsimp only [z]
      rw [feed_busy N s o a [] P (r+1) t (by omega)]
      simp [completed]
    · by_cases htq : t ≤ r+4*e
      · obtain ⟨u,k,hu⟩ := bQ (t-r) (by omega) (by omega)
        rw [show t = r+(t-r) by omega, feed_add, hP, hu]
        simp [completed]
      · obtain ⟨u,k,hu⟩ := bH (t-(r+4*e)) (by omega) (by omega)
        rw [show t = r+4*e+(t-(r+4*e)) by omega, feed_add, hQEnd, hu]
        simp [completed]

end First

private def firstControl : Network := (1, [(0,10),(0,4),(0,2),(0,2)], [])
private def firstTape (arrival : ℕ) (t : ℕ) : List Job :=
  (if t = 0 then [[3]] else []) ++ (if t = 1 then [[1],[1]] else []) ++
  (if t = arrival then [[2]] else [])
private def firstCut : Queues := ([],[⟨0,[0],9⟩])

/-- Moving the only H from tick 15 to its dispatch tick 16 changes the
old-waiters-first execution. The earlier H works under either rule. -/
example (o : EventOrder) : feed firstControl 0 o (firstTape 15) firstCut 18 =
    ([[3]],[⟨0,[2],1⟩]) := by cases o <;> decide +kernel

example : feed firstControl 0 .oldWaitersFirst (firstTape 16) firstCut 18 =
    ([[2]],[⟨0,[3],1⟩]) ∧ feed firstControl 0 .arrivalsFirst (firstTape 16) firstCut 18 =
    ([[3]],[⟨0,[2],1⟩]) := by decide +kernel

#print axioms first_receiver_duration
#print axioms receiver_first_frame

end QueueLocal
