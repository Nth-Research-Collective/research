import ReceiverLocal

namespace QueueLocal

open Challenge

private theorem noBetter_perm {N : Network} {s c : ℕ} {j : Job} {w v : List Job}
    (hp : w.Perm v) (h : NoBetter N s c j v) : NoBetter N s c j w :=
  fun x hx => h x (hp.mem_iff.mp hx)

private theorem noBetter_cons {N : Network} {s c d : ℕ} {j tail : Job} {w : List Job}
    (hcd : c ≤ d) (he : d = c → d :: tail = j) (hw : NoBetter N s c j w) :
    NoBetter N s c j ((d :: tail) :: w) := by
  intro x hx k kt hhead hs
  rcases List.mem_cons.mp hx with rfl | hx
  · cases hhead
    exact ⟨hcd, he⟩
  · exact hw x hx k kt hhead hs

/-- A type restriction on a queue, not a sorting requirement. -/
def DataJobs (H L : Job) (w : List Job) : Prop := ∀ x ∈ w, x = H ∨ x = L

namespace DataJobs

theorem append {H L : Job} {u v : List Job} (hu : DataJobs H L u) (hv : DataJobs H L v) :
    DataJobs H L (u ++ v) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx
  · exact hv x hx

theorem erase {H L : Job} {w : List Job} (hw : DataJobs H L w) (j : Job) :
    DataJobs H L (w.erase j) := fun x hx => hw x (List.erase_subset hx)

private theorem noBetter {N : Network} {s c h l : ℕ} {j ht lt : Job} {w : List Job}
    (hw : DataJobs (h :: ht) (l :: lt) w) (hh : c ≤ h) (hl : c ≤ l)
    (eh : h = c → h :: ht = j) (el : l = c → l :: lt = j) : NoBetter N s c j w := by
  intro x hx d dt hhead _
  rcases hw x hx with rfl | rfl
  · cases hhead
    exact ⟨hh, eh⟩
  · cases hhead
    exact ⟨hl, el⟩

end DataJobs

/-- State just after tick `t` of a frame. The state before tick zero
can have a job with residual one, which completes at that tick. -/
def frameAt (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job) (z : Queues)
    (t : ℕ) : Queues := feed N s o (fun i => a (i+1)) (tickLocal N s o z (a 0)) t

theorem frameAt_add (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job) (z : Queues)
    (t k : ℕ) : frameAt N s o a z (t+k) =
      feed N s o (fun i => a (t+i+1)) (frameAt N s o a z t) k :=
  feed_add N s o _ _ t k

section Later

variable {N : Network} {s p q h l e : ℕ} {pt qt ht lt : Job}
local notation "P" => (p :: pt)
local notation "Q" => (q :: qt)
local notation "H" => (h :: ht)
local notation "L" => (l :: lt)

/-- Later receiver frame with symbolic ticks per unit `e`. Between tick
zero and offset one the two control jobs arrive, in either order and
possibly with data jobs. Other arrivals in the frame are data jobs.
The final high dispatch uses only the stock strictly before offset eight.
At the tick before offset nine its residual is one. -/
theorem receiver_later_frame (o : EventOrder) (a : ℕ → List Job) (w d : List Job)
    (v : List Service) (he : 0 < e) (hend : advance v = [])
    (horder : p < q ∧ q < h ∧ h < l)
    (hstation : N.station p = s ∧ N.station q = s ∧ N.station h = s)
    (hservice : N.service p = 5*e ∧ N.service q = 2*e ∧ N.service h = e)
    (hOld : H ∈ w) (hw : DataJobs H L w) (hzero : DataJobs H L (a 0))
    (hctrl : (gathered (fun i => a (i+1)) (e-1)).Perm (P :: Q :: d))
    (hd : DataJobs H L d)
    (ha1 : DataJobs H L (a e))
    (ha2 : DataJobs H L (gathered (fun i => a (e+i+1)) (5*e-1)))
    (ha6 : DataJobs H L (a (6*e)))
    (ha3 : DataJobs H L (gathered (fun i => a (6*e+i+1)) (2*e-1)))
    (ha8 : DataJobs H L (a (8*e)))
    (ha4 : DataJobs H L (gathered (fun i => a (8*e+i+1)) (e-1)))
    (hEnough : 1 < (w ++ a 0 ++ d ++ a e ++ gathered (fun i => a (e+i+1)) (5*e-1) ++
      a (6*e) ++ gathered (fun i => a (6*e+i+1)) (2*e-1)).count H) :
    ∃ w0 w1 w6 w8 wf : List Job,
      frameAt N s o a (w,v) 0 = (w0, [⟨s,H,e⟩]) ∧
      frameAt N s o a (w,v) e = (w1, [⟨s,P,5*e⟩]) ∧
      frameAt N s o a (w,v) (6*e) = (w6, [⟨s,Q,2*e⟩]) ∧
      frameAt N s o a (w,v) (8*e) = (w8, [⟨s,H,e⟩]) ∧
      frameAt N s o a (w,v) (9*e-1) = (wf, [⟨s,H,1⟩]) ∧
      DataJobs H L wf ∧
      wf.count H = (w ++ a 0 ++ d ++ a e ++ gathered (fun i => a (e+i+1)) (5*e-1) ++
        a (6*e) ++ gathered (fun i => a (6*e+i+1)) (2*e-1) ++
        a (8*e) ++ gathered (fun i => a (8*e+i+1)) (e-1)).count H - 2 ∧
      wf.count L = (w ++ a 0 ++ d ++ a e ++ gathered (fun i => a (e+i+1)) (5*e-1) ++
        a (6*e) ++ gathered (fun i => a (6*e+i+1)) (2*e-1) ++
        a (8*e) ++ gathered (fun i => a (8*e+i+1)) (e-1)).count L := by
  obtain ⟨hpq, hqh, hhl⟩ := horder
  obtain ⟨hps, hqs, hhs⟩ := hstation
  obtain ⟨hpS, hqS, hhS⟩ := hservice
  have hH : ∀ {u}, DataJobs H L u → NoBetter N s h H u :=
    fun hu => hu.noBetter (by omega) (by omega) (fun _ => rfl) (by omega)
  have hQ : ∀ {u}, DataJobs H L u → NoBetter N s q Q u :=
    fun hu => hu.noBetter (by omega) (by omega) (by omega) (by omega)
  have hP : ∀ {u}, DataJobs H L u → NoBetter N s p P u :=
    fun hu => hu.noBetter (by omega) (by omega) (by omega) (by omega)
  let w0 := w.erase H ++ a 0
  have hw0 : DataJobs H L w0 := (hw.erase _).append hzero
  have at0 : frameAt N s o a (w,v) 0 = (w0, [⟨s,H,e⟩]) := by
    simpa only [frameAt, feed, hhS] using tick_start_old_minimum o hhs hend hOld (hH hw) (hH hzero)
  let u1 := w0 ++ gathered (fun i => a (i+1)) (e-1)
  have pu1 : u1.Perm (P :: Q :: (w0 ++ d)) := by
    exact (hctrl.append_left w0).trans (List.perm_append_comm_assoc w0 [P,Q] d)
  let w1 := u1.erase P ++ a e
  have pw1 : w1.Perm (Q :: (w0 ++ d ++ a e)) := by
    simpa only [List.erase_cons_head, List.cons_append] using (pu1.erase P).append_right (a e)
  have at1 : frameAt N s o a (w,v) e = (w1, [⟨s,P,5*e⟩]) := by
    have hf := frameAt_add N s o a (w,v) 0 e
    rw [at0] at hf
    simp only [Nat.zero_add] at hf
    rw [hf]
    have halign : e-1+1 = e := by omega
    have h1 := feed_start_next N s o (fun i => a (i+1)) w0 H e he p pt hps
      (pu1.mem_iff.mpr (by simp))
      (noBetter_perm pu1 (noBetter_cons (by omega) (fun _ => rfl)
        (noBetter_cons (by omega) (by omega) (hP (hw0.append hd)))))
      (by rw [halign]; exact hP ha1)
    simpa only [halign, hpS] using h1
  let d6 := w0 ++ d ++ a e ++ gathered (fun i => a (e+i+1)) (5*e-1)
  have hd6 : DataJobs H L d6 := ((hw0.append hd).append ha1).append ha2
  let u6 := w1 ++ gathered (fun i => a (e+i+1)) (5*e-1)
  have pu6 : u6.Perm (Q :: d6) := pw1.append_right _
  let w6 := u6.erase Q ++ a (6*e)
  have pw6 : w6.Perm (d6 ++ a (6*e)) := by
    simpa only [List.erase_cons_head] using (pu6.erase Q).append_right _
  have at6 : frameAt N s o a (w,v) (6*e) = (w6, [⟨s,Q,2*e⟩]) := by
    rw [show 6*e = e+5*e by omega, frameAt_add, at1]
    have halign : e + (5*e-1) + 1 = 6*e := by omega
    have h6 := feed_start_next N s o (fun i => a (e+i+1)) w1 P (5*e) (by omega) q qt hqs
      (pu6.mem_iff.mpr (by simp))
      (noBetter_perm pu6 (noBetter_cons (by omega) (fun _ => rfl) (hQ hd6)))
      (by rw [halign]; exact hQ ha6)
    simpa only [halign, hqS] using h6
  let d8 := d6 ++ a (6*e) ++ gathered (fun i => a (6*e+i+1)) (2*e-1)
  have hd8 : DataJobs H L d8 := (hd6.append ha6).append ha3
  let u8 := w6 ++ gathered (fun i => a (6*e+i+1)) (2*e-1)
  have pu8 : u8.Perm d8 := pw6.append_right _
  have hc8 : 0 < d8.count H := by
    simp only [d8, d6, w0, List.count_append, List.count_erase_self] at hEnough ⊢
    omega
  let w8 := u8.erase H ++ a (8*e)
  have at8 : frameAt N s o a (w,v) (8*e) = (w8, [⟨s,H,e⟩]) := by
    rw [show 8*e = 6*e+2*e by omega, frameAt_add, at6]
    have halign : 6*e + (2*e-1) + 1 = 8*e := by omega
    have h8 := feed_start_next N s o (fun i => a (6*e+i+1)) w6 Q (2*e) (by omega) h ht hhs
      (pu8.mem_iff.mpr (List.count_pos_iff.mp hc8)) (noBetter_perm pu8 (hH hd8))
      (by rw [halign]; exact hH ha8)
    simpa only [halign, hhS] using h8
  let wf := w8 ++ gathered (fun i => a (8*e+i+1)) (e-1)
  have at9 : frameAt N s o a (w,v) (9*e-1) = (wf, [⟨s,H,1⟩]) := by
    rw [show 9*e-1 = 8*e+(e-1) by omega, frameAt_add, at8,
      feed_busy _ _ _ _ _ _ _ _ (by omega), show e-(e-1) = 1 by omega]
  have hu8 : DataJobs H L u8 := fun x hx => hd8 x (pu8.mem_iff.mp hx)
  refine ⟨w0,w1,w6,w8,wf,at0,at1,at6,at8,at9,((hu8.erase _).append ha8).append ha4,?_,?_⟩
  · simp only [wf, w8, List.count_append, List.count_erase_self]
    rw [pu8.count_eq H]
    simp only [d8, d6, w0, List.count_append, List.count_erase_self]
    have hp : 0 < w.count H := List.count_pos_iff.mpr hOld
    simp only [List.count_append] at hEnough
    omega
  · have hne : L ≠ H := by
      intro heq
      cases heq
      omega
    simp only [wf, w8, List.count_append, List.count_erase_of_ne hne]
    rw [pu8.count_eq L]
    simp only [d8, d6, w0, List.count_append, List.count_erase_of_ne hne]

end Later

/-- A service with residual `r` at offset `t` holds through offset
`t+r-1`, even when new jobs arrive. -/
theorem frameAt_busy_from {N : Network} {s : ℕ} {o : EventOrder} {a : ℕ → List Job}
    {z : Queues} {w : List Job} {j : Job} {t r k : ℕ}
    (h : frameAt N s o a z t = (w, [⟨s,j,r⟩])) (hk : k < r) :
    frameAt N s o a z (t+k) =
      (w ++ gathered (fun i => a (t+i+1)) k, [⟨s,j,r-k⟩]) := by
  rw [frameAt_add, h, feed_busy _ _ _ _ _ _ _ _ hk]

private def checkNetwork : Network := (2, [(0,10),(0,4),(0,2),(0,1)], [])
private def checkTape (delivery t : ℕ) : List Job :=
  if t = 1 then [[0],[1]] else if t = delivery then [[2]] else []
private def checkInitial : Queues := ([[2],[3]], [])

example (o : EventOrder) :
    frameAt checkNetwork 0 o (checkTape 15) checkInitial 16 = ([[3]], [⟨0,[2],2⟩]) := by
  cases o <;> decide +kernel

-- Move the second H arrival from just before dispatch to the same tick.
example : frameAt checkNetwork 0 .oldWaitersFirst (checkTape 16) checkInitial 16 =
    ([[2]], [⟨0,[3],1⟩]) := by decide +kernel

#print axioms receiver_later_frame

end QueueLocal
