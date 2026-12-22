import SenderWindow

namespace QueueLocal

open Challenge

theorem feed_eq_silent (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job)
    (z : Queues) (n : ℕ) (h : ∀ i < n, a i = []) :
    feed N s o a z n = silent N s o n z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [feed, silent, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem silent_finish_to_old_minimum {N : Network} {s c : ℕ} {tail : Job}
    (o : EventOrder) (w : List Job) (j : Job) (r : ℕ) (hr : 0 < r)
    (hs : N.station c = s) (hm : (c :: tail) ∈ w) (hw : NoBetter N s c (c :: tail) w) :
    silent N s o r (w,[⟨s,j,r⟩]) = (w.erase (c :: tail), [⟨s,c :: tail,N.service c⟩]) := by
  have h := silent_busy N s o w j r (r-1) (by omega)
  rw [show r-(r-1) = 1 by omega] at h
  nth_rw 1 [show r = (r-1)+1 by omega]
  rw [silent, h, tick_start_old_minimum o hs rfl hm hw (by simp [NoBetter]), List.append_nil]

section Later

variable {N : Network} {s p q l : ℕ} {pt qt lt : Job}
local notation "P" => (p :: pt)
local notation "Q" => (q :: qt)
local notation "L" => (l :: lt)

/-- The input list at index `i` is the batch at tick `i+1`. The initial
state already includes the low release at tick zero. -/
def senderTape (e mode : ℕ) (pJob qJob : Job) (i : ℕ) : List Job :=
  if i+1 = 50*e then [qJob] else if i+1 = (900-100*mode)*e then [pJob] else []

private theorem noBetter_low (n : ℕ) : NoBetter N s l L (List.replicate n L) := by
  intro u hu c ct hc _
  rw [(List.mem_replicate.mp hu).2] at hc ⊢
  cases hc
  exact ⟨le_rfl, fun _ => rfl⟩

private theorem noBetter_q (n : ℕ) (hql : q < l) :
    NoBetter N s q Q (List.replicate n L ++ [Q]) := by
  intro u hu c ct hc _
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hu
  rcases hu with ⟨_, he⟩ | he <;> rw [he] at hc ⊢ <;> cases hc
  · exact ⟨hql.le, by omega⟩
  · exact ⟨le_rfl, fun _ => rfl⟩

private theorem later_gaps (e mode d : ℕ) (he : 0 < e) (hm : 1 ≤ mode ∧ mode ≤ 3)
    (hd : d ≤ e) :
    50*e < (500-100*mode)*e+d ∧
    (500-100*mode)*e+d+200*e = (700-100*mode)*e+d ∧
    (700-100*mode)*e+d < (900-100*mode)*e := by
  obtain ⟨hm1,hm3⟩ := hm
  interval_cases mode <;> simp <;> omega

/-- In a later sender frame Q arrives while the carried P is still
running. Q starts on P completion, then L starts on Q completion. These
states follow from the arrival tape and the carried P residual. -/
theorem sender_later_handoff (o : EventOrder) (n e mode d : ℕ)
    (he : 0 < e) (hm : 1 ≤ mode ∧ mode ≤ 3) (hd : d ≤ e)
    (hqs : N.station q = s) (hls : N.station l = s) (hql : q < l)
    (hqS : N.service q = 200*e) (hlS : N.service l = e) :
    let r := (500-100*mode)*e+d
    let init : Queues := (List.replicate (n+1) L, [⟨s,P,r⟩])
    let atTick := feed N s o (senderTape e mode P Q) init
    atTick (50*e) = (List.replicate (n+1) L ++ [Q], [⟨s,P,r-50*e⟩]) ∧
    atTick r = (List.replicate (n+1) L, [⟨s,Q,200*e⟩]) ∧
    atTick ((700-100*mode)*e+d) = (List.replicate n L, [⟨s,L,e⟩]) := by
  dsimp only
  let tQ := 50*e
  let r := (500-100*mode)*e+d
  let tL := (700-100*mode)*e+d
  let tP := (900-100*mode)*e
  let a := senderTape e mode P Q
  let init : Queues := (List.replicate (n+1) L, [⟨s,P,r⟩])
  let atTick := feed N s o a init
  change atTick tQ = _ ∧ atTick r = _ ∧ atTick tL = _
  obtain ⟨hr,hL,hgap⟩ := later_gaps e mode d he hm hd
  change tQ < r at hr
  change r+200*e = tL at hL
  change tL < tP at hgap
  have hQpos : 0 < tQ := by dsimp [tQ]; omega
  have htQ : atTick tQ = (List.replicate (n+1) L ++ [Q], [⟨s,P,r-tQ⟩]) := by
    have ha : ∀ i < tQ-1, a i = [] := by
      intro i hi
      have h₁ : i+1 ≠ tQ := by omega
      have h₂ : i+1 ≠ tP := by omega
      change (if i+1 = tQ then [Q] else if i+1 = tP then [P] else []) = []
      rw [if_neg h₁, if_neg h₂]
    have hQ : a (tQ-1) = [Q] := by
      have haQ : tQ-1+1 = tQ := by omega
      change (if tQ-1+1 = tQ then [Q] else if tQ-1+1 = tP then [P] else []) = [Q]
      rw [if_pos haQ]
    have hs := feed_eq_silent N s o a init (tQ-1) ha
    have hb := silent_busy N s o (List.replicate (n+1) L) P r (tQ-1) (by omega)
    change atTick (tQ-1) = _ at hs
    change silent N s o (tQ-1) init = _ at hb
    have hstep : atTick tQ = tickLocal N s o (atTick (tQ-1)) (a (tQ-1)) :=
      congrArg atTick (show tQ = (tQ-1)+1 by omega)
    rw [hstep, hs, hb, hQ, tick_busy _ _ _ _ _ _ _ (by omega)]
    rw [show r-(tQ-1)-1 = r-tQ by omega]
  have hsilent (start len : ℕ) (hstart : tQ ≤ start) (hend : start+len < tP) :
      atTick (start+len) = silent N s o len (atTick start) := by
    rw [show atTick (start+len) = _ from feed_add N s o a init start len]
    apply feed_eq_silent
    intro i hi
    have h₁ : start+i+1 ≠ tQ := by omega
    have h₂ : start+i+1 ≠ tP := by omega
    change (if start+i+1 = tQ then [Q] else if start+i+1 = tP then [P] else []) = []
    rw [if_neg h₁, if_neg h₂]
  have htR : atTick r = (List.replicate (n+1) L, [⟨s,Q,200*e⟩]) := by
    have hf := hsilent tQ (r-tQ) (by omega) (by omega)
    rw [show tQ+(r-tQ) = r by omega, htQ] at hf
    have hmQ : Q ∈ List.replicate (n+1) L ++ [Q] := by simp
    have hs := silent_finish_to_old_minimum o _ P (r-tQ) (by omega) hqs hmQ (noBetter_q (n+1) hql)
    have hne : Q ≠ L := by intro h; cases h; omega
    have hnot : Q ∉ List.replicate (n+1) L := by simp [List.mem_replicate, hne]
    rw [List.erase_append_right _ hnot, List.erase_cons_head, List.append_nil, hqS] at hs
    exact hf.trans hs
  have htL : atTick tL = (List.replicate n L, [⟨s,L,e⟩]) := by
    have hf := hsilent r (200*e) (by omega) (by omega)
    rw [hL, htR] at hf
    have hmem : L ∈ List.replicate (n+1) L := by simp
    have hs := silent_finish_to_old_minimum o (List.replicate (n+1) L) Q
      (200*e) (by omega) hls hmem (noBetter_low (n+1))
    rw [List.replicate_succ, List.erase_cons_head, hlS] at hs
    exact hf.trans hs
  exact ⟨htQ,htR,htL⟩

/-- The early signals now follow on the actual local sender tape. No
arrival to this sender is assumed before its next P except the Q pulse. -/
theorem sender_later_early (o : EventOrder) (n e mode d transit k : ℕ)
    (he : 0 < e) (hm : 1 ≤ mode ∧ mode ≤ 3) (hd : d ≤ e) (ht : transit ≤ e)
    (hqs : N.station q = s) (hls : N.station l = s) (hql : q < l)
    (hqS : N.service q = 200*e) (hlS : N.service l = e) (hlt : lt ≠ [])
    (hk : k < min (n+1) 2) :
    let r := (500-100*mode)*e+d
    let tL := (700-100*mode)*e+d
    let init : Queues := (List.replicate (n+1) L, [⟨s,P,r⟩])
    completed s (feed N s o (senderTape e mode P Q) init (tL+(k+1)*e-1)).2 = some lt ∧
    tL+(k+1)*e+transit < 800*e := by
  dsimp only
  let tL := (700-100*mode)*e+d
  let tP := (900-100*mode)*e
  let r := (500-100*mode)*e+d
  let a := senderTape e mode P Q
  let init : Queues := (List.replicate (n+1) L, [⟨s,P,r⟩])
  let len := (k+1)*e-1
  change completed s (feed N s o a init (tL+(k+1)*e-1)).2 = some lt ∧ _
  obtain ⟨htick,hP,hdeadline⟩ := later_window_first_deliveries o n e mode d transit k he hlS hls hlt hm hd ht hk
  have hdurn : 0 < (k+1)*e := Nat.mul_pos (by omega) he
  have h₀ : tL+(k+1)*e-1 = tL+len := by dsimp [len]; omega
  have h₁ : 50*e < tL := by
    obtain ⟨hr, hL, _⟩ := later_gaps e mode d he hm hd
    dsimp [tL]
    omega
  have h₂ : tL+(k+1)*e < tP := hP
  have hseq := (sender_later_handoff (p := p) (pt := pt) (qt := qt) (lt := lt)
    o n e mode d he hm hd hqs hls hql hqS hlS).2.2
  have hs : ∀ i < len, a (tL+i) = [] := by
    intro i hi
    have hq : tL+i+1 ≠ 50*e := by omega
    have hp : tL+i+1 ≠ tP := by dsimp [len] at hi; omega
    change (if tL+i+1 = 50*e then [Q] else if tL+i+1 = tP then [P] else []) = []
    rw [if_neg hq, if_neg hp]
  refine ⟨?_, hdeadline⟩
  rw [h₀, feed_add, feed_eq_silent _ _ _ _ _ _ hs, hseq]
  exact htick

end Later

private def checkStation : Network := (1, [(0,2),(0,1),(0,1)], [])
private def checkPrefix : Queues := ([[2]], [⟨0,[0],2⟩])
private def checkPulse (t i : ℕ) : List Job := if i = t then [[1]] else []

example (o : EventOrder) :
    feed checkStation 0 o (checkPulse 0) checkPrefix 2 = ([[2]], [⟨0,[1],1⟩]) := by
  cases o <;> decide +kernel

example : feed checkStation 0 .oldWaitersFirst (checkPulse 1) checkPrefix 2 =
    ([[1]], [⟨0,[2],1⟩]) := by decide +kernel

#print axioms sender_later_handoff
#print axioms sender_later_early

end QueueLocal
