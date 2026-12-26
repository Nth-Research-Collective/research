import Orthant.Cuts

/-! # Successor of a cut, induction along cuts, stage lemma (Section 4.1 of the paper) -/

namespace Orthant
open Set Sol Filter Topology
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y : Crd ι → ℝ → ℝ}

/-- The next cut after a cut `s` with `C1 s > 0`. -/
noncomputable def nxt (n : Net ℝ ι) (X : Crd ι → ℝ → ℝ) (s : ℝ) : ℝ := s + (n.B + 2) * X .C1 s

/-- `S(s,t) = B h₁(s,t)`. -/
noncomputable def SS (n : Net ℝ ι) (Y : Crd ι → ℝ → ℝ) (s t : ℝ) : ℝ := n.B * (Y .C1 t - Y .C1 s)

namespace Sol
variable (h : Fl n X Y) (g : n.Good) {s t u v r : ℝ}
include h g

/-- Lemma 4.2(b): one turn, exactly. -/
theorem turn0 (hs : Cut X s) (hL : 0 < X .C1 s) :
    ∃ t1 t2, ClockTurn n X Y s (n.B * X .C1 s) (0 + 0) 0 t1 t2 (nxt n X s) ∧ Cut X (nxt n X s) ∧
      t2 = s + 2 * X .C1 s := by
  have hB := g.B0
  obtain ⟨t1, t2, t3, C⟩ := h.clock_turn g (L := n.B * X .C1 s) hs.nn (by positivity) le_rfl le_rfl osc0
    hs.c0.le hs.c2.le rfl (by simp; positivity)
  have e1 := C.len1; have e2 := C.len2; have e3 := C.len3
  simp only [add_zero, mul_zero, abs_nonpos_iff] at e1 e2 e3
  rw [mul_div_cancel_left₀ _ hB.ne'] at e1 e2
  have e4 : t3 = nxt n X s := by unfold nxt; linarith
  subst e4
  have hn : 0 ≤ nxt n X s := by have := hs.nn; unfold nxt; positivity
  refine ⟨t1, t2, C, ⟨hn, C.zero, le_antisymm ?_ (h.nonneg _ _ hn)⟩, by linarith⟩
  have := C.c2 _ ⟨C.h3, le_rfl⟩; simpa using this

theorem lt_nxt (hL : 0 < X .C1 s) : s < nxt n X s := by
  have := g.B0; unfold nxt; have : 0 < (n.B + 2) * X .C1 s := by positivity
  linarith

/-- There is no cut between a cut and its successor. -/
theorem no_cut (hs : Cut X s) (hL : 0 < X .C1 s) (hu : Cut X u) (h1 : s < u) (h2 : u < nxt n X s) : False := by
  have hB := g.B0
  obtain ⟨t1, t2, C, -, e2⟩ := h.turn0 g hs hL
  rcases le_total t2 u with h3 | h3
  · have e := h.eC0 hu.nn h2.le
    have c0 := (C.c0const _ ⟨C.h3, le_rfl⟩).trans (C.c0const _ ⟨h3, h2.le⟩).symm
    have c1 := C.h1post _ ⟨C.h3, le_rfl⟩
    have c2 := h.mono .C1 _ _ (by linarith [C.h1, C.h2, hs.nn]) h3
    rw [c0, C.zero, hu.c0] at e
    have : Y .C1 (nxt n X s) - Y .C1 u ≤ 0 := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + n.B)
    linarith
  · obtain ⟨v, v1, v2, v3, v4, v5⟩ := h.step0 g hs.nn hs.c0
    have H2 : ∀ w, s ≤ w → w ≤ t2 → Y .C2 w = Y .C2 s := fun w w1 w2 => by
      have := h.mono .C2 s w hs.nn w1
      have := h.mono .C2 w t2 (hs.nn.trans w1) w2
      have := C.h2pre
      linarith
    rcases le_total u v with h4 | h4
    · have p := h.phase0 g le_rfl le_rfl osc0 hs.nn h1.le hs.c0.le fun w hw => v5 w hw.1 (hw.2.trans h4)
      have e := h.eC2 hs.nn h1.le
      rw [hu.c2, hs.c2, H2 u h1.le h3] at e
      linarith [p.1]
    · have e0 := h.eC1 hs.nn v1
      rw [v4, v5 v v1 le_rfl, H2 v v1 (h4.trans h3),
        h.yc_const g hs.nn v1 (H2 v v1 (h4.trans h3))] at e0
      have p := h.phase0 g le_rfl le_rfl osc0 hs.nn v1 hs.c0.le fun w hw => v5 w hw.1 hw.2
      have p2 := h.phase1 g le_rfl osc0 (hs.nn.trans v1) h4 v4 fun w hw => by
        rw [H2 w (v1.trans hw.1) (hw.2.trans h3), H2 v v1 (h4.trans h3)]
      have e := h.eC0 (hs.nn.trans v1) h4
      have m := h.mono .C0 v u (hs.nn.trans v1) h4
      have q := mul_le_mul_of_nonneg_left p2.1 (by linarith : 0 ≤ 1 + n.B)
      rw [hu.c0, v3] at e
      have uv : u = v := by nlinarith
      have e3 := h.eC2 hs.nn v1
      rw [← uv, hu.c2, hs.c2, H2 u h1.le h3] at e3
      rw [← uv] at p e0
      linarith [p.1]

theorem SS_nxt (hs : Cut X s) (hL : 0 < X .C1 s) : SS n Y s (nxt n X s) = n.B * X .C1 s := by
  obtain ⟨t1, t2, C, -, -⟩ := h.turn0 g hs hL
  have e := C.bh1
  simp only [add_zero, mul_zero, abs_nonpos_iff] at e
  have c1 := C.h1post _ ⟨C.h3, le_rfl⟩
  have c2 := h.mono .C1 _ _ (hs.nn.trans (C.h1.trans C.h2)) C.h3
  have : Y .C1 (nxt n X s) = Y .C1 t2 := by linarith
  unfold SS; rw [this]; linarith

theorem L_nxt (hs : Cut X s) (hL : 0 < X .C1 s) : X .C1 s / 2 ≤ X .C1 (nxt n X s) := by
  have hB := g.B0
  obtain ⟨t1, t2, C, -, -⟩ := h.turn0 g hs hL
  have e := C.next
  simp only [add_zero, mul_zero, abs_nonpos_iff] at e
  have c2 := h.mono .c _ _ (hs.nn.trans (C.h1.trans C.h2)) C.h3
  have := mul_nonneg (by linarith [g.Mpos] : 0 ≤ n.M) (sub_nonneg.2 c2)
  have : n.B * (X .C1 s / 2) ≤ n.B * X .C1 (nxt n X s) := by linarith
  exact le_of_mul_le_mul_left this hB

/-- Lemma 4.2(c). -/
theorem SS_ge (hs : Cut X s) (ht : Cut X t) (hst : s ≤ t) : (t - s) / 3 ≤ SS n Y s t ∧ SS n Y s t ≤ t - s ∧
    (X .C1 s = 0 → 99 / 100 * SS n Y s t ≤ Y .C2 t - Y .C2 s) := by
  have hB := g.B0; have hB' := g.B_ge
  have e0 := h.eC0 hs.nn hst
  have e2 := h.eC2 hs.nn hst
  rw [hs.c0, ht.c0] at e0
  rw [hs.c2, ht.c2] at e2
  have H0 := h.mono .C2 s t hs.nn hst
  have H1 := h.mono .C1 s t hs.nn hst
  have HT := h.h2_le g le_rfl osc0 hs.nn hst
  obtain ⟨H, hH⟩ : ∃ H, H = Y .C2 t - Y .C2 s := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = t - s := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ H, H = Y .C1 t - Y .C1 s := ⟨_, rfl⟩
  have key : (1 + n.B) * h1 = (T + H) / 2 := by rw [hh1, hH, hT]; linarith
  have h10 : 0 ≤ h1 := by linarith
  have b1 : 2500 * h1 ≤ n.B * h1 := mul_le_mul_of_nonneg_right hB' h10
  have hSS : SS n Y s t = n.B * h1 := by rw [hh1]; rfl
  rw [hSS, ← hT, ← hH]
  refine ⟨by linarith, by linarith, fun hC => ?_⟩
  have e1 := h.eC1 hs.nn hst
  have n1 := h.nonneg .C1 t ht.nn
  have yc := h.yc_le g le_rfl osc0 hs.nn hst
  have yc0 := h.mono .c s t hs.nn hst
  have bi := B_inv g
  rw [hC] at e1
  have MM : n.M / n.B * (Y .c t - Y .c s) ≤ 1 / 2500 * H := by
    have hM := g.Mpos
    have q1 : n.M / n.B * (Y .c t - Y .c s) ≤ n.M / n.B * (n.Mc * H) :=
      mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (MB_le g).1
    have q2 : n.M / n.B * n.Mc ≤ 1 / 2500 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hB (by norm_num)]
      unfold Net.B; linarith
    have := mul_le_mul_of_nonneg_right q2 (by linarith : 0 ≤ H)
    linarith
  have q3 := mul_le_mul_of_nonneg_right bi.2 (by linarith : 0 ≤ H)
  have e1' : 0 ≤ -T + h1 + H + 1 / (2 * n.B) * H + 1 / 2500 * H := by
    rw [hT, hh1]; rw [hH] at MM ⊢; linarith
  linarith

omit g in
/-- `S` is additive. -/
theorem SS_add : SS n Y s t + SS n Y t u = SS n Y s u := by unfold SS; ring

omit h g in
/-- Lemma 4.2(d), first part. -/
theorem _root_.Orthant.Net.Good.cut_right (g : n.Good) (h : Fl n X Y) (hs : Cut X s) (h0 : X .C1 s = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, Cut X t ∧ s < t ∧ t < s + ε := by
  obtain ⟨K, hK, G⟩ := g.growth
  obtain ⟨K', hK', G'⟩ := g.cut_near
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (2 * (1 + K' * (3 * K))) := ⟨_, rfl⟩
  have pos : 0 < 1 + K' * (3 * K) := by positivity
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δe : δ * (1 + K' * (3 * K)) = ε / 2 := by rw [hδ]; field_simp
  obtain ⟨t, t1, t2, t3⟩ := G' X Y h (s + δ) (by linarith [hs.nn])
  have a := G X Y h
  have a0 := a .C0 s (s + δ) hs.nn (by linarith)
  have a1 := a .C1 s (s + δ) hs.nn (by linarith)
  have a2 := a .C2 s (s + δ) hs.nn (by linarith)
  rw [hs.c0] at a0; rw [h0] at a1; rw [hs.c2] at a2
  have := mul_le_mul_of_nonneg_left (by linarith : X .C0 (s + δ) + X .C1 (s + δ) + X .C2 (s + δ) ≤ 3 * K * δ) hK'
  exact ⟨t, t1, by linarith, by linarith⟩

/-- Lemma 4.3, induction along cuts. -/
theorem induct (f : ℝ → ℝ) (hr : Cut X r) (ht : Cut X t) (hrt : r ≤ t)
    (hc : ∀ s, Cut X s → r ≤ s → s ≤ t → X .C1 s = 0 → ContinuousWithinAt f {s | Cut X s} s)
    (h1 : ∀ s, Cut X s → r ≤ s → nxt n X s ≤ t → 0 < X .C1 s → f (nxt n X s) ≤ f s)
    (h0 : ∀ s, Cut X s → r ≤ s → s < t → X .C1 s = 0 →
      ∃ ε > 0, ∀ t', Cut X t' → s < t' → t' ≤ s + ε → t' ≤ t → f t' ≤ f s) : f t ≤ f r := by
  have hB := g.B0
  let A : Set ℝ := {t' | Cut X t' ∧ r ≤ t' ∧ t' ≤ t ∧ ∀ u, Cut X u → r ≤ u → u ≤ t' → f u ≤ f r}
  have rA : r ∈ A := ⟨hr, le_rfl, hrt, fun u _ h1 h2 => by rw [le_antisymm h2 h1]⟩
  have bA : BddAbove A := ⟨t, fun u hu => hu.2.2.1⟩
  obtain ⟨a, ha⟩ : ∃ a, a = sSup A := ⟨_, rfl⟩
  have lub := isLUB_csSup ⟨r, rA⟩ bA
  rw [← ha] at lub
  have acl : a ∈ closure A := lub.mem_closure ⟨r, rA⟩
  have aC : Cut X a := (h.closed_cut.closure_subset_iff.2 fun u (hu : u ∈ A) => hu.1) acl
  have ra : r ≤ a := lub.1 rA
  have at' : a ≤ t := lub.2 fun u hu => hu.2.2.1
  have below : ∀ u, Cut X u → r ≤ u → u < a → f u ≤ f r := fun u u1 u2 u3 => by
    obtain ⟨t', t1, t2⟩ := (lt_isLUB_iff lub).1 u3
    exact t1.2.2.2 u u1 u2 t2.le
  have fa : f a ≤ f r := by
    by_cases haA : a ∈ A
    · exact haA.2.2.2 a aC ra le_rfl
    have C1a : X .C1 a = 0 := by
      by_contra hne
      have pos : 0 < X .C1 a := lt_of_le_of_ne (h.nonneg _ _ aC.nn) (Ne.symm hne)
      have cont := h.cwa .C1 aC.nn
      have ev : ∀ᶠ u in 𝓝[{t | Cut X t}] a, X .C1 a / 2 < X .C1 u ∧ a - X .C1 a / 2 < u :=
        (cont.eventually (lt_mem_nhds (by linarith))).and
          (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by linarith)))
      obtain ⟨U, hU, hUo⟩ := mem_nhdsWithin.1 ev
      obtain ⟨u, uU, uA⟩ := mem_closure_iff.1 acl U hU hUo.1
      obtain ⟨p1, p2⟩ := hUo.2 ⟨uU, uA.1⟩
      have ua : u < a := lt_of_le_of_ne (lub.1 uA) fun e => haA (e ▸ uA)
      refine h.no_cut g uA.1 (by linarith) aC ua ?_
      unfold nxt
      nlinarith
    have cont := hc a aC ra at' C1a
    have cA : ContinuousWithinAt f A a := cont.mono fun u (hu : u ∈ A) => hu.1
    haveI := mem_closure_iff_nhdsWithin_neBot.1 acl
    exact le_of_tendsto cA (eventually_nhdsWithin_of_forall fun u hu => hu.2.2.2 u hu.1 hu.2.1 le_rfl)
  have upto : ∀ u, Cut X u → r ≤ u → u ≤ a → f u ≤ f r := fun u u1 u2 u3 => by
    rcases u3.lt_or_eq with e | e
    · exact below u u1 u2 e
    · rw [e]; exact fa
  rcases at'.lt_or_eq with hlt | e
  swap
  · rw [← e]; exact fa
  exfalso
  rcases (h.nonneg .C1 a aC.nn).lt_or_eq with pos | z
  · obtain ⟨_, _, _, C, _⟩ := h.turn0 g aC pos
    have hn := h.lt_nxt g pos
    have le : nxt n X a ≤ t := by
      by_contra hlt'; exact h.no_cut g aC pos ht hlt (not_le.1 hlt')
    have : nxt n X a ∈ A := ⟨C, ra.trans hn.le, le, fun u u1 u2 u3 => by
      rcases le_or_gt u a with h' | h'
      · exact upto u u1 u2 h'
      · have : u = nxt n X a := by
          by_contra hne; exact h.no_cut g aC pos u1 h' (lt_of_le_of_ne u3 hne)
        rw [this]; exact (h1 a aC ra le pos).trans fa⟩
    exact absurd (lub.1 this) (not_le.2 hn)
  · obtain ⟨ε, ε0, H⟩ := h0 a aC ra hlt z.symm
    obtain ⟨u, u1, u2, u3⟩ := g.cut_right h aC z.symm (lt_min ε0 (sub_pos.2 hlt))
    have m1 := min_le_left ε (t - a); have m2 := min_le_right ε (t - a)
    have : u ∈ A := ⟨u1, ra.trans u2.le, by linarith, fun w w1 w2 w3 => by
      rcases le_or_gt w a with h' | h'
      · exact upto w w1 w2 h'
      · exact (H w w1 h' (by linarith) (by linarith)).trans fa⟩
    exact absurd (lub.1 this) (not_le.2 u2)

/-- Lemma 4.4, the stage lemma. -/
theorem stage (T : ℝ → Prop) (V : ℝ → ℝ) {r0 γ : ℝ} (hγ : 0 < γ) (hr0 : Cut X r0)
    (Tc : IsClosed {s | Cut X s ∧ T s}) (V0 : ∀ s, Cut X s → r0 ≤ s → 0 ≤ V s)
    (Vc : ∀ s, Cut X s → r0 ≤ s → X .C1 s = 0 → ContinuousWithinAt V {s | Cut X s} s)
    (VT : ∀ s, Cut X s → r0 ≤ s → X .C1 s = 0 → T s → V s = 0)
    (i1 : ∀ s, Cut X s → r0 ≤ s → 0 < X .C1 s → T s → T (nxt n X s))
    (i2 : ∀ s, Cut X s → r0 ≤ s → 0 < X .C1 s → ¬ T s →
      T (nxt n X s) ∨ V (nxt n X s) ≤ V s - γ * (n.B * X .C1 s))
    (i3 : ∀ s, Cut X s → r0 ≤ s → X .C1 s = 0 → ¬ T s →
      ∃ ε > 0, ∀ t, Cut X t → s < t → t ≤ s + ε → V t ≤ V s - γ * SS n Y s t) :
    ∀ t, Cut X t → r0 + 3 / γ * V r0 < t → T t := by
  have hB := g.B0
  have cS : ∀ r s, Cut X s → ContinuousWithinAt (fun t => SS n Y r t) {s | Cut X s} s := fun r s hs => by
    have : ContinuousWithinAt (Y .C1) {s | Cut X s} s := (h.contY .C1 s hs.nn).mono fun _ hu => hu.nn
    exact continuousWithinAt_const.mul (this.sub continuousWithinAt_const)
  have fall : ∀ r t, Cut X r → Cut X t → r0 ≤ r → r ≤ t → (∀ s, Cut X s → r ≤ s → s ≤ t → ¬ T s) →
      V t + γ * SS n Y r t ≤ V r := fun r t hr ht h0r hrt no => by
    have := h.induct g (fun t' => V t' + γ * SS n Y r t') hr ht hrt
      (fun s s1 s2 s3 s4 => (Vc s s1 (h0r.trans s2) s4).add (continuousWithinAt_const.mul (cS r s s1)))
      (fun s s1 s2 s3 s4 => by
        obtain ⟨_, _, _, C, _⟩ := h.turn0 g s1 s4
        have hn := h.lt_nxt g s4
        have q := (i2 s s1 (h0r.trans s2) s4 (no s s1 s2 (hn.le.trans s3))).resolve_left
          (no _ C (s2.trans hn.le) s3)
        have e := h.SS_nxt g s1 s4
        have a := h.SS_add (s := r) (t := s) (u := nxt n X s)
        rw [← a, e]; linarith)
      (fun s s1 s2 s3 s4 => by
        obtain ⟨ε, ε0, H⟩ := i3 s s1 (h0r.trans s2) s4 (no s s1 s2 s3.le)
        refine ⟨ε, ε0, fun t' t1 t2 t3 _ => ?_⟩
        have a := h.SS_add (s := r) (t := s) (u := t')
        have := H t' t1 t2 t3
        rw [← a]; linarith)
    have z : SS n Y r r = 0 := by unfold SS; ring
    beta_reduce at this
    rw [z] at this; linarith
  intro t ht hlt
  have Vr0 := V0 r0 hr0 le_rfl
  have r0t : r0 ≤ t := by
    have : 0 ≤ 3 / γ * V r0 := by positivity
    linarith
  by_contra hT
  obtain ⟨r, r1, r2, r3, r4⟩ : ∃ r, Cut X r ∧ r0 ≤ r ∧ r ≤ t ∧ T r := by
    by_contra hcon
    push Not at hcon
    have f := fall r0 t hr0 ht le_rfl r0t fun s s1 s2 s3 => hcon s s1 s2 s3
    have a := (h.SS_ge g hr0 ht r0t).1
    have b := V0 t ht r0t
    have c := mul_le_mul_of_nonneg_left a hγ.le
    have : t - r0 ≤ 3 / γ * V r0 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith
    linarith
  let A : Set ℝ := {s | Cut X s ∧ T s} ∩ Icc r t
  have cA : IsCompact A := isCompact_Icc.inter_left Tc
  obtain ⟨a, aA, ha⟩ := cA.exists_isGreatest ⟨r, ⟨r1, r4⟩, le_rfl, r3⟩
  have at' : a < t := lt_of_le_of_ne aA.2.2 fun e => hT (e ▸ aA.1.2)
  have r0a := r2.trans aA.2.1
  have C1a : X .C1 a = 0 := by
    by_contra hne
    have pos : 0 < X .C1 a := lt_of_le_of_ne (h.nonneg _ _ aA.1.1.nn) (Ne.symm hne)
    obtain ⟨_, _, _, C, _⟩ := h.turn0 g aA.1.1 pos
    have hn := h.lt_nxt g pos
    have le : nxt n X a ≤ t := by
      by_contra hlt'; exact h.no_cut g aA.1.1 pos ht at' (not_le.1 hlt')
    exact absurd (ha ⟨⟨C, i1 a aA.1.1 r0a pos aA.1.2⟩, aA.2.1.trans hn.le, le⟩) (not_le.2 hn)
  have Va := VT a aA.1.1 r0a C1a aA.1.2
  have sp := (h.SS_ge g aA.1.1 ht at'.le).1
  have pos : 0 < γ * ((t - a) / 3) := by have := sub_pos.2 at'; positivity
  -- `V + γ S(r', t) ≤ V r'` for cuts `r'` just after `a`, and the right side tends to `0`
  have cont : ContinuousWithinAt (fun r' => V r' + γ * SS n Y a r') {s | Cut X s} a :=
    (Vc a aA.1.1 r0a C1a).add (continuousWithinAt_const.mul (cS a a aA.1.1))
  have z : SS n Y a a = 0 := by unfold SS; ring
  have ev : ∀ᶠ u in 𝓝[{t | Cut X t}] a, V u + γ * SS n Y a u < γ * ((t - a) / 3) := by
    refine cont.eventually (gt_mem_nhds ?_)
    beta_reduce; rw [Va, z]; linarith
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 ev
  obtain ⟨u, u1, u2, u3⟩ := g.cut_right h aA.1.1 C1a (lt_min ε0 (sub_pos.2 at'))
  have m1 := min_le_left ε (t - a); have m2 := min_le_right ε (t - a)
  have q := hε ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, u1⟩
  have f := fall u t u1 ht (r0a.trans u2.le) (by linarith) fun s s1 s2 s3 s4 =>
    absurd (ha ⟨⟨s1, s4⟩, aA.2.1.trans (u2.le.trans s2), s3⟩) (not_le.2 (u2.trans_le s2))
  have ad := h.SS_add (s := a) (t := u) (u := t)
  have b := V0 t ht r0t
  have c := mul_le_mul_of_nonneg_left sp hγ.le
  simp only [mem_setOf_eq] at q
  rw [← ad] at c
  linarith

end Sol
end Orthant
