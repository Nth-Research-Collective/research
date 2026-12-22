import LaterFrame

namespace QueueLocal

open Challenge

/-- Helper: `phaseFrom` after `k * len + i` ticks equals `phaseFrom` from the
shifted phase of `(step N o)^[k * len] z`. -/
private theorem phaseFrom_add (period phase a b : ℕ) :
    phaseFrom period phase (a + b) = phaseFrom period (phaseFrom period phase a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, phaseFrom, phaseFrom, ih]

/-- Exact per-frame invariant across all `m` frames of a counter-pair run
(`1 ≤ f ≤ m`, `m + pMode = n + 2`) on the frozen `Challenge.step`
trajectory under either simultaneous-event rule. -/
theorem pair_run_invariant {N : Network} (S : PairSystem N)
    (o : EventOrder) (z : State) (n pMode qMode m : ℕ) (v0 : List Service)
    (probesA probesB : ℕ → ℕ → DetectorBlock)
    (hProbes : ∀ j < m, PairProbes S (probesA j) (probesB j))
    (hp : 1 ≤ pMode ∧ pMode ≤ 3) (hq : 1 ≤ qMode ∧ qMode ≤ 3)
    (hm : m + pMode = n + 2) (hmpos : 1 ≤ m)
    (hv0 : advance v0 = []) (hv0_none : completed S.send v0 = none)
    (hz_recv : project N S.recv (z.waiting, z.serving) =
      ([], [⟨S.recv, [S.pA], (5 - pMode)*(100*S.e) + 1⟩]))
    (hz_send : project N S.send (z.waiting, z.serving) =
      (List.replicate n [S.lB, S.cB, S.hA], v0))
    (hz_detA : project N S.detA (z.waiting, z.serving) = ([], []))
    (hz_detB : project N S.detB (z.waiting, z.serving) = ([], []))
    (hext_send0 : ∀ i < 900*S.e,
      waitingAt N S.send ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lB, S.cB, S.hA]]
        else if i = 50*S.e then [[S.pB]]
        else if i = (900 - 100*qMode)*S.e then [[S.pB]]
        else [])
    (hext_recv0 : ∀ i < 900*S.e,
      waitingAt N S.recv ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lA, S.cA, S.hB]]
        else if i = 50*S.e then [[S.qA], [S.qA]]
        else [])
    (hext_send_later : ∀ j, 1 ≤ j → j < m → ∀ i < 900*S.e,
      waitingAt N S.send ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if i = 0 then [[S.lB, S.cB, S.hA]]
        else if i = 50*S.e then [[S.qB]]
        else if i = (900 - 100*qMode)*S.e then [[S.pB]]
        else [])
    (hext_recv_later : ∀ j, 1 ≤ j → j < m → ∀ i < 900*S.e,
      waitingAt N S.recv ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if i = 0 then [[S.lA, S.cA, S.hB]]
        else if i = 50*S.e then [[S.pA], [S.qA]]
        else [])
    (hext_detA : ∀ j < m, ∀ i < 900*S.e,
      waitingAt N S.detA ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if (probesA j (i / S.e)).hasProbe && (i % S.e == S.xA) then
          [(probesA j (i / S.e)).probeClass :: (probesA j (i / S.e)).probeTail]
        else [])
    (hext_detB : ∀ j < m, ∀ i < 900*S.e,
      waitingAt N S.detB ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if (probesB j (i / S.e)).hasProbe && (i % S.e == S.xB) then
          [(probesB j (i / S.e)).probeClass :: (probesB j (i / S.e)).probeTail]
        else []) :
    ∀ f, 1 ≤ f → f ≤ m →
      let u := (step N o)^[f * (900 * S.e)] z
      ∃ b dPrev : ℕ, ∃ w : List Job,
        dPrev ≤ 1 ∧
        project N S.send (u.waiting, u.serving) =
          (List.replicate b [S.lB, S.cB, S.hA],
            [⟨S.send, [S.pB], (500 - 100*qMode)*S.e + dPrev*S.e + 1⟩]) ∧
        project N S.recv (u.waiting, u.serving) = (w, [⟨S.recv, [S.hA], 1⟩]) ∧
        DataJobs [S.hA] [S.lA, S.cA, S.hB] w ∧
        b + w.count [S.hA] = m - f ∧
        w.count [S.lA, S.cA, S.hB] = f ∧
        (f < m → 1 ≤ w.count [S.hA]) ∧
        (f = m → b = 0 ∧ w.count [S.hA] = 0 ∧ dPrev = 0) ∧
        project N S.detA (u.waiting, u.serving) = ([], []) ∧
        project N S.detB (u.waiting, u.serving) = ([], []) := by
  intro f hf1 hfm
  induction f with
  | zero => omega
  | succ f ih =>
    by_cases hf0 : f = 0
    · subst hf0
      simp only [Nat.zero_add, Nat.one_mul]
      let S0 := S.toFirstFrameSystem pMode qMode hp hq (probesA 0) (probesB 0) (hProbes 0 (by omega))
      have hpm : pMode ≤ n + 1 := by omega
      have hA0 : ∀ i < 900*S.e, waitingAt N S.detA ((N.2.2.filter fun (k, _) =>
          k == phaseFrom N.period z.phase i).map Prod.snd) =
          if (probesA 0 (i / S.e)).hasProbe && (i % S.e == S.xA) then
            [(probesA 0 (i / S.e)).probeClass :: (probesA 0 (i / S.e)).probeTail]
          else [] := fun i hi => by
        simpa only [Nat.zero_mul, Nat.zero_add] using hext_detA 0 (by omega) i hi
      have hB0 : ∀ i < 900*S.e, waitingAt N S.detB ((N.2.2.filter fun (k, _) =>
          k == phaseFrom N.period z.phase i).map Prod.snd) =
          if (probesB 0 (i / S.e)).hasProbe && (i % S.e == S.xB) then
            [(probesB 0 (i / S.e)).probeClass :: (probesB 0 (i / S.e)).probeTail]
          else [] := fun i hi => by
        simpa only [Nat.zero_mul, Nat.zero_add] using hext_detB 0 (by omega) i hi
      obtain ⟨hS, ⟨wf, hR, hwfD, hwfH, hwfL⟩, hA, hB⟩ :=
        first_frame_concrete_closed S0 o z n v0 hpm hv0 hv0_none hz_recv hz_send hz_detA hz_detB
          hext_send0 hext_recv0 hA0 hB0
      dsimp only [S0, PairSystem.toFirstFrameSystem] at hS hR hwfD hwfH hwfL hA hB
      let d0 := finalPExtra o qMode n
      let del0 := min (n + 1) (400 - 100*qMode + d0)
      let b0 := n - (399 - 100*qMode) - d0
      have hd0 : d0 ≤ 1 := by dsimp only [d0, finalPExtra]; split <;> decide
      have hd0_impl : d0 = 1 → 400 - 100*qMode ≤ n := by
        intro h; dsimp only [d0, finalPExtra] at h; split at h <;> simp_all
      have hb0_eq : b0 = n + 1 - del0 := by
        dsimp only [b0, del0]
        by_cases h1 : d0 = 1
        · have := hd0_impl h1; omega
        · have : d0 = 0 := by omega
          omega
      have hearly : min (n + 1) (pMode + 1) ≤ del0 := by
        obtain ⟨hp1, hp3⟩ := hp; obtain ⟨hq1, hq3⟩ := hq
        dsimp only [del0]; omega
      have hstock := first_frame_stock n pMode m del0 del0 hm hmpos hearly
        ⟨le_rfl, Nat.min_le_left _ _⟩
      refine ⟨b0, d0, wf, hd0, hS, hR, hwfD, ?_, hwfL, ?_, ?_, hA, hB⟩
      · rw [hb0_eq, hwfH]; exact hstock.2.1
      · intro hlt; rw [hwfH]; exact hstock.2.2.1 hlt
      · intro heq1
        have hdel : del0 = n + 1 := hstock.2.2.2 heq1.symm
        have hn_lt : n < 400 - 100*qMode := by
          obtain ⟨hp1, hp3⟩ := hp; obtain ⟨hq1, hq3⟩ := hq; omega
        have hd0_zero : d0 = 0 := by
          simp [d0, finalPExtra, show ¬ (400 - 100*qMode ≤ n) by omega]
        refine ⟨by rw [hb0_eq, hdel]; omega,
          by rw [hwfH]; dsimp only [del0, d0] at hdel; rw [hdel]; omega, hd0_zero⟩
    · -- Inductive step: frame `f` (`1 ≤ f < m`) to frame `f + 1`.
      obtain ⟨b, dPrev, w, hdPrev, hS_prev, hR_prev, hwD, hSum, hwL, hWait, _, hA_prev, hB_prev⟩ :=
        ih (by omega) (by omega)
      let uf := (step N o)^[f * (900 * S.e)] z
      have hstep_eq : (step N o)^[(f + 1) * (900 * S.e)] z = (step N o)^[900 * S.e] uf := by
        dsimp only [uf]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Function.iterate_add_apply]
      have hphase (i : ℕ) : phaseFrom N.period uf.phase i =
          phaseFrom N.period z.phase (f * (900 * S.e) + i) := by
        dsimp only [uf]
        rw [iterated_phase, ← phaseFrom_add]
      have hWait1 : 1 ≤ w.count [S.hA] := hWait (by omega)
      obtain ⟨hS_next, ⟨wf, hR_next, hwfD, hwfH, hwfL⟩, hA_next, hB_next, hCons⟩ :=
        later_frame_concrete_closed S o uf w b qMode dPrev (probesA f) (probesB f)
          (hProbes f (by omega)) hq hdPrev hwD hWait1 hR_prev hS_prev hA_prev hB_prev
          (fun i hi => by rw [hphase i]; exact hext_send_later f (by omega) (by omega) i hi)
          (fun i hi => by rw [hphase i]; exact hext_recv_later f (by omega) (by omega) i hi)
          (fun i hi => by rw [hphase i]; exact hext_detA f (by omega) i hi)
          (fun i hi => by rw [hphase i]; exact hext_detB f (by omega) i hi)
      let k := laterPExtra o dPrev b
      let del := min (b + 1) (200 - dPrev + k)
      let b' := b - (199 - dPrev) - k
      have hk : k ≤ 1 := by dsimp only [k, laterPExtra]; split <;> decide
      have hb'_eq : b' = b + 1 - del := by dsimp only [b', del, k] at hCons ⊢; omega
      have hearly : min (b + 1) 2 ≤ del := by dsimp only [del]; omega
      have hstock := later_frame_stock (m - f) b (w.count [S.hA]) del del hSum hWait1 hearly
        ⟨le_rfl, Nat.min_le_left _ _⟩
      rw [← hstep_eq] at hS_next hR_next hA_next hB_next
      refine ⟨b', k, wf, hk, hS_next, hR_next, hwfD, ?_, ?_, ?_, ?_, hA_next, hB_next⟩
      · rw [hb'_eq, hwfH]
        have := hstock.2.1
        omega
      · rw [hwfL, hwL]
      · intro hlt; rw [hwfH]; exact hstock.2.2.1 (by omega)
      · intro heqm
        obtain ⟨hb0, hw1, hdel1⟩ := hstock.2.2.2 (by omega)
        have hk0 : k = 0 := by
          simp [k, laterPExtra, hb0, show ¬ (200 - dPrev ≤ 0) by omega]
        refine ⟨by rw [hb'_eq, hb0, hdel1], by rw [hwfH, hw1]; dsimp only [del, k] at hdel1; rw [hdel1], hk0⟩

/-- Full Lemma 1 run transition on the concrete 4-station frozen `Challenge.step`
trajectory under either simultaneous-event rule: starting from boundary state
`(n, pMode)` with `m = n + 2 - pMode ≥ 1`, after `m` frames (`m * 900 * e` ticks)
the pair stands in exact swapped boundary state `(m, qMode)` with empty detectors. -/
theorem pair_run_transition {N : Network} (S : PairSystem N)
    (o : EventOrder) (z : State) (n pMode qMode m : ℕ) (v0 : List Service)
    (probesA probesB : ℕ → ℕ → DetectorBlock)
    (hProbes : ∀ j < m, PairProbes S (probesA j) (probesB j))
    (hp : 1 ≤ pMode ∧ pMode ≤ 3) (hq : 1 ≤ qMode ∧ qMode ≤ 3)
    (hm : m + pMode = n + 2) (hmpos : 1 ≤ m)
    (hv0 : advance v0 = []) (hv0_none : completed S.send v0 = none)
    (hz_recv : project N S.recv (z.waiting, z.serving) =
      ([], [⟨S.recv, [S.pA], (5 - pMode)*(100*S.e) + 1⟩]))
    (hz_send : project N S.send (z.waiting, z.serving) =
      (List.replicate n [S.lB, S.cB, S.hA], v0))
    (hz_detA : project N S.detA (z.waiting, z.serving) = ([], []))
    (hz_detB : project N S.detB (z.waiting, z.serving) = ([], []))
    (hext_send0 : ∀ i < 900*S.e,
      waitingAt N S.send ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lB, S.cB, S.hA]]
        else if i = 50*S.e then [[S.pB]]
        else if i = (900 - 100*qMode)*S.e then [[S.pB]]
        else [])
    (hext_recv0 : ∀ i < 900*S.e,
      waitingAt N S.recv ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lA, S.cA, S.hB]]
        else if i = 50*S.e then [[S.qA], [S.qA]]
        else [])
    (hext_send_later : ∀ j, 1 ≤ j → j < m → ∀ i < 900*S.e,
      waitingAt N S.send ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if i = 0 then [[S.lB, S.cB, S.hA]]
        else if i = 50*S.e then [[S.qB]]
        else if i = (900 - 100*qMode)*S.e then [[S.pB]]
        else [])
    (hext_recv_later : ∀ j, 1 ≤ j → j < m → ∀ i < 900*S.e,
      waitingAt N S.recv ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if i = 0 then [[S.lA, S.cA, S.hB]]
        else if i = 50*S.e then [[S.pA], [S.qA]]
        else [])
    (hext_detA : ∀ j < m, ∀ i < 900*S.e,
      waitingAt N S.detA ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if (probesA j (i / S.e)).hasProbe && (i % S.e == S.xA) then
          [(probesA j (i / S.e)).probeClass :: (probesA j (i / S.e)).probeTail]
        else [])
    (hext_detB : ∀ j < m, ∀ i < 900*S.e,
      waitingAt N S.detB ((N.2.2.filter fun (k, _) =>
        k == phaseFrom N.period z.phase (j*(900*S.e) + i)).map Prod.snd) =
        if (probesB j (i / S.e)).hasProbe && (i % S.e == S.xB) then
          [(probesB j (i / S.e)).probeClass :: (probesB j (i / S.e)).probeTail]
        else []) :
    let u := (step N o)^[m * (900 * S.e)] z
    project N S.send (u.waiting, u.serving) =
      ([], [⟨S.send, [S.pB], (500 - 100*qMode)*S.e + 1⟩]) ∧
    project N S.recv (u.waiting, u.serving) =
      (List.replicate m [S.lA, S.cA, S.hB], [⟨S.recv, [S.hA], 1⟩]) ∧
    project N S.detA (u.waiting, u.serving) = ([], []) ∧
    project N S.detB (u.waiting, u.serving) = ([], []) := by
  dsimp only
  obtain ⟨b, dPrev, w, _, hS, hR, hwD, _, hwL, _, hTerm, hA, hB⟩ :=
    pair_run_invariant S o z n pMode qMode m v0 probesA probesB hProbes hp hq hm hmpos
      hv0 hv0_none hz_recv hz_send hz_detA hz_detB hext_send0 hext_recv0 hext_send_later
      hext_recv_later hext_detA hext_detB m hmpos le_rfl
  obtain ⟨hb0, hwH0, hd0⟩ := hTerm rfl
  have hwEq : w = List.replicate m [S.lA, S.cA, S.hB] := by
    have h := dataJobs_eq_replicate hwD hwH0
    rw [hwL] at h
    exact h
  rw [hb0, hd0, Nat.zero_mul, Nat.add_zero, List.replicate_zero] at hS
  rw [hwEq] at hR
  exact ⟨hS, hR, hA, hB⟩

-- Nondegenerate 2-frame witness (m = 2, n = 2, pMode = 2, qMode = 1, e = 4, 7200 ticks).
private def twoFrameNet : Network :=
  (400,
    [(1, 2000), (1, 800), (1, 400), (1, 4),
     (2, 2000), (2, 800), (2, 400), (2, 4),
     (3, 2), (3, 1), (4, 2), (4, 1)],
    [(0, [3, 8, 6]), (0, [7, 10, 2]),
     (5, [9, 99]), (5, [11, 99]),
     (200, [1]), (200, [1]), (200, [4]), (3200, [4]),
     (3600, [3, 8, 6]), (3600, [7, 10, 2]),
     (3605, [9, 99]), (3605, [11, 99]),
     (3800, [0]), (3800, [1]), (3800, [5]), (6800, [4])])

private def twoFrameProbeA (_ i : ℕ) : DetectorBlock := ⟨false, i == 1, 9, [99]⟩
private def twoFrameProbeB (_ i : ℕ) : DetectorBlock := ⟨false, i == 1, 11, [99]⟩

private def twoFrameSystem : PairSystem twoFrameNet where
  recv := 1
  send := 2
  detA := 3
  detB := 4
  pA := 0
  qA := 1
  hA := 2
  lA := 3
  cA := 8
  pB := 4
  qB := 5
  hB := 6
  lB := 7
  cB := 10
  e := 4
  xA := 1
  xB := 1
  stations := by decide
  distinct := by decide
  he := by decide
  horderA := by decide
  hstationA := by decide
  hsvcA := by decide
  horderB := by decide
  hstationB := by decide
  hsvcB := by decide
  hdetA_c := by decide
  hdetB_c := by decide
  hxA := by decide
  hxB := by decide

private def twoFrameInit : State := ⟨0, [[7, 10, 2], [7, 10, 2]], [⟨1, [0], 1201⟩]⟩

private theorem phaseFrom_twoFrame (i : ℕ) (hi : i < 7200) :
    phaseFrom twoFrameNet.period 0 i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [phaseFrom, ih (by omega)]
    exact Nat.mod_eq_of_lt (by change i + 1 < 18 * 400; omega)

private theorem twoFrame_ext_empty (s t : ℕ)
    (h : t ≠ 0 ∧ t ≠ 5 ∧ t ≠ 200 ∧ t ≠ 3200 ∧ t ≠ 3600 ∧ t ≠ 3605 ∧ t ≠ 3800 ∧ t ≠ 6800) :
    waitingAt twoFrameNet s ((twoFrameNet.2.2.filter fun (k, _) => k == t).map Prod.snd) = [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp [twoFrameNet, waitingAt, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
    Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8]

/-- Nondegenerate 2-frame run transition on frozen `Challenge.step`: starting
from `(n = 2, pMode = 2)` with `qMode = 1`, after 2 frames (`7200` ticks)
under either tie rule, the pair stands in exact swapped boundary state `(2, 1)`. -/
theorem concrete_two_frame_run (o : EventOrder) :
    let u := (step twoFrameNet o)^[7200] twoFrameInit
    project twoFrameNet 2 (u.waiting, u.serving) = ([], [⟨2, [4], 1601⟩]) ∧
    project twoFrameNet 1 (u.waiting, u.serving) = ([[3, 8, 6], [3, 8, 6]], [⟨1, [2], 1⟩]) ∧
    project twoFrameNet 3 (u.waiting, u.serving) = ([], []) ∧
    project twoFrameNet 4 (u.waiting, u.serving) = ([], []) := by
  have hProbes : ∀ j < 2, PairProbes twoFrameSystem (twoFrameProbeA j) (twoFrameProbeB j) := by
    intro j _
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => by dsimp [twoFrameProbeA]; decide,
      fun _ => by dsimp [twoFrameProbeB]; decide, fun _ => by dsimp [twoFrameProbeA]; decide,
      fun _ => by dsimp [twoFrameProbeB]; decide, fun _ => by dsimp [twoFrameProbeA]; decide,
      fun _ => by dsimp [twoFrameProbeB]; decide, ?_, ?_⟩
    · intro _ s hs
      dsimp only [twoFrameProbeA, twoFrameSystem] at hs ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> decide
    · intro _ s hs
      dsimp only [twoFrameProbeB, twoFrameSystem] at hs ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> decide
  have h := pair_run_transition twoFrameSystem o twoFrameInit 2 2 1 2 []
    twoFrameProbeA twoFrameProbeB hProbes (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi => by
      dsimp only [twoFrameInit, twoFrameSystem] at hi ⊢
      rw [phaseFrom_twoFrame i (by omega)]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      rw [twoFrame_ext_empty 2 i (by omega), if_neg h0, if_neg h200, if_neg h3200])
    (fun i hi => by
      dsimp only [twoFrameInit, twoFrameSystem] at hi ⊢
      rw [phaseFrom_twoFrame i (by omega)]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      rw [twoFrame_ext_empty 1 i (by omega), if_neg h0, if_neg h200])
    (fun j hj1 hj2 i hi => by
      have hj : j = 1 := by omega
      subst hj
      dsimp only [twoFrameInit, twoFrameSystem] at hi ⊢
      rw [phaseFrom_twoFrame _ (by omega)]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      rw [twoFrame_ext_empty 2 _ (by omega), if_neg h0, if_neg h200, if_neg h3200])
    (fun j hj1 hj2 i hi => by
      have hj : j = 1 := by omega
      subst hj
      dsimp only [twoFrameInit, twoFrameSystem] at hi ⊢
      rw [phaseFrom_twoFrame _ (by omega)]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      rw [twoFrame_ext_empty 1 _ (by omega), if_neg h0, if_neg h200])
    (fun j hj i hi => by
      dsimp only [twoFrameInit, twoFrameSystem] at hi ⊢
      rw [phaseFrom_twoFrame _ (by omega)]
      interval_cases j <;>
      · by_cases h0 : i = 0; · subst h0; decide
        by_cases h5 : i = 5; · subst h5; decide
        by_cases h200 : i = 200; · subst h200; decide
        by_cases h3200 : i = 3200; · subst h3200; decide
        have hnp' : ∀ k, ¬ (((twoFrameProbeA k (i / 4)).hasProbe && (i % 4 == 1)) = true) := by
          intro k; simp only [twoFrameProbeA, Bool.and_eq_true, beq_iff_eq]; omega
        rw [twoFrame_ext_empty 3 _ (by omega), if_neg (hnp' _)])
    (fun j hj i hi => by
      dsimp only [twoFrameInit, twoFrameSystem] at hi ⊢
      rw [phaseFrom_twoFrame _ (by omega)]
      interval_cases j <;>
      · by_cases h0 : i = 0; · subst h0; decide
        by_cases h5 : i = 5; · subst h5; decide
        by_cases h200 : i = 200; · subst h200; decide
        by_cases h3200 : i = 3200; · subst h3200; decide
        have hnp' : ∀ k, ¬ (((twoFrameProbeB k (i / 4)).hasProbe && (i % 4 == 1)) = true) := by
          intro k; simp only [twoFrameProbeB, Bool.and_eq_true, beq_iff_eq]; omega
        rw [twoFrame_ext_empty 4 _ (by omega), if_neg (hnp' _)])
  exact h

#print axioms pair_run_invariant
#print axioms pair_run_transition
#print axioms concrete_two_frame_run

end QueueLocal
