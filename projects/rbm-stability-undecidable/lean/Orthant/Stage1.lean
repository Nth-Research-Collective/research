import Orthant.CutsB

/-! # Late cuts, and stage 1: the timers (Section 4.2 of the paper) -/

namespace Orthant
open Set Sol Filter Topology
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y : Crd ι → ℝ → ℝ}

/-- `P` holds at every late cut. "Late" means later than a constant times the size of the start. -/
def Ev (n : Net ℝ ι) (P : (Crd ι → ℝ → ℝ) → (Crd ι → ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ X Y, Fl n X Y → ∀ t, Cut X t → K * tot X 0 < t → P X Y t

namespace Ev
variable {P Q : (Crd ι → ℝ → ℝ) → (Crd ι → ℝ → ℝ) → ℝ → Prop}

theorem triv : Ev n fun _ _ _ => True := ⟨0, le_rfl, fun _ _ _ _ _ _ => trivial⟩

theorem all {κ : Type} [Fintype κ] {P : κ → (Crd ι → ℝ → ℝ) → (Crd ι → ℝ → ℝ) → ℝ → Prop}
    (H : ∀ i, Ev n (P i)) : Ev n fun X Y t => ∀ i, P i X Y t := by
  choose K hK HK using H
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, fun X Y h t ht hlt i => HK i X Y h t ht ?_⟩
  have := Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_right this (h.tot0 le_rfl)).trans_lt hlt

theorem mono (hP : Ev n P) (H : ∀ X Y, Fl n X Y → ∀ t, Cut X t → P X Y t → Q X Y t) : Ev n Q := by
  obtain ⟨K, hK, HK⟩ := hP
  exact ⟨K, hK, fun X Y h t ht hlt => H X Y h t ht (HK X Y h t ht hlt)⟩

/-- If `P` holds at all cuts from `r` on, and this forces `Q` after a time that is linear in the
size of the state at `r`, then `P ∧ Q` holds at late cuts. -/
theorem step (hP : Ev n P) (g : n.Good) (hQ : ∃ K, 0 ≤ K ∧ ∀ X Y, Fl n X Y → ∀ r, Cut X r →
    (∀ t, Cut X t → r ≤ t → P X Y t) → ∀ t, Cut X t → r + K * tot X r < t → Q X Y t) :
    Ev n fun X Y t => P X Y t ∧ Q X Y t := by
  obtain ⟨K1, hK1, H1⟩ := hP
  obtain ⟨K2, hK2, H2⟩ := hQ
  obtain ⟨G, hG, HG⟩ := g.growth
  obtain ⟨Kc, hKc, HC⟩ := g.cut_near
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (Crd ι) * G := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  obtain ⟨a1, ha1⟩ : ∃ a, a = 1 + m * (K1 + 1) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = K1 + 1 + 3 * Kc * a1 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, a = 1 + m * a2 := ⟨_, rfl⟩
  have a10 : 0 ≤ a1 := by rw [ha1]; positivity
  have a20 : 0 < a2 := by rw [ha2]; positivity
  have a30 : 0 ≤ a3 := by rw [ha3]; positivity
  have a21 : K1 + 1 ≤ a2 := by rw [ha2]; have : 0 ≤ 3 * Kc * a1 := by positivity
                               linarith
  refine ⟨a2 + K2 * a3 + 1, by positivity, fun X Y h t ht hlt => ?_⟩
  have T0 := h.tot0 le_rfl
  have gr : ∀ s, 0 ≤ s → tot X s ≤ tot X 0 + m * s := fun s hs => by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => HG X Y h i 0 s le_rfl hs
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero, ← mul_assoc,
      ← hm] at this
    exact this
  obtain ⟨u, hu⟩ : ∃ u, u = t / (a2 + K2 * a3 + 1) := ⟨_, rfl⟩
  have pos : 0 < a2 + K2 * a3 + 1 := by positivity
  have tu : t = (a2 + K2 * a3 + 1) * u := by rw [hu]; field_simp
  have u1 : tot X 0 < u := by rw [tu] at hlt; exact lt_of_mul_lt_mul_left hlt pos.le
  have u0 : 0 < u := by linarith
  have s0 : 0 ≤ (K1 + 1) * u := by positivity
  obtain ⟨r, r1, r2, r3⟩ := HC X Y h _ s0
  have c0 := h.le_tot .C0 s0; have c1 := h.le_tot .C1 s0; have c2 := h.le_tot .C2 s0
  have q1 : tot X ((K1 + 1) * u) ≤ a1 * u := by
    have := gr _ s0; rw [ha1]; linarith
  have q2 : r ≤ a2 * u := by
    have := mul_le_mul_of_nonneg_left (by linarith : X .C0 ((K1 + 1) * u) + X .C1 ((K1 + 1) * u)
      + X .C2 ((K1 + 1) * u) ≤ 3 * (a1 * u)) hKc
    rw [ha2]; linarith
  have q3 : tot X r ≤ a3 * u := by
    have := gr _ r1.nn
    have := mul_le_mul_of_nonneg_left q2 m0
    rw [ha3]; linarith
  have q4 := mul_le_mul_of_nonneg_left q3 hK2
  have q5 : K1 * tot X 0 < r := by
    have := mul_le_mul_of_nonneg_left u1.le hK1; linarith
  have all : ∀ t, Cut X t → r ≤ t → P X Y t := fun t ht hrt => H1 X Y h t ht (q5.trans_le hrt)
  have rt : r + K2 * tot X r < t := by rw [tu]; linarith
  have q6 : 0 ≤ K2 * tot X r := mul_nonneg hK2 (h.tot0 r1.nn)
  exact ⟨all t ht (by linarith), H2 X Y h r r1 all t ht rt⟩

end Ev

namespace Sol
variable (h : Fl n X Y) (g : n.Good) {s t u v r : ℝ}
include h

/-- A positive coordinate stays positive for some time, and its regulator is constant. -/
theorem right_pos (i : Crd ι) (hs : 0 ≤ s) (hp : 0 < X i s) :
    ∃ ε > 0, ∀ u, s ≤ u → u ≤ s + ε → Y i u = Y i s := by
  obtain ⟨ε, ε0, H⟩ := Metric.mem_nhdsWithin_iff.1 ((h.contX i s hs).eventually (lt_mem_nhds hp))
  refine ⟨ε / 2, by positivity, fun u h1 h2 => h.flat i s u hs h1 fun w hw => H ⟨?_, hs.trans hw.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2]

include g
/-- The clock regulators in one turn. -/
theorem turn_clock (hs : Cut X s) (hL : 0 < X .C1 s) : ∃ t1 t2,
    ClockTurn n X Y s (n.B * X .C1 s) (0 + 0) 0 t1 t2 (nxt n X s) ∧ Cut X (nxt n X s) ∧ s ≤ t2 ∧
    t2 ≤ nxt n X s ∧ (∀ u ∈ Icc s t2, Y .C2 u = Y .C2 s) ∧ (∀ u ∈ Icc t2 (nxt n X s), Y .C1 u = Y .C1 t2) ∧
    (∀ r u, t2 ≤ r → r ≤ u → u ≤ nxt n X s → Y .C2 u - Y .C2 r = u - r) ∧
    nxt n X s - t2 = n.B * X .C1 s ∧ n.B * (Y .C1 t2 - Y .C1 s) = n.B * X .C1 s := by
  obtain ⟨t1, t2, C, Cn, e2⟩ := h.turn0 g hs hL
  have a := C.h1.trans C.h2
  refine ⟨t1, t2, C, Cn, a, C.h3, fun u hu => ?_, fun u hu => ?_, fun r u h1 h2 h3 => ?_, ?_, ?_⟩
  · have := h.mono .C2 s u hs.nn hu.1; have := h.mono .C2 u t2 (hs.nn.trans hu.1) hu.2
    have := C.h2pre; linarith
  · have := h.mono .C1 t2 u (hs.nn.trans a) hu.1; have := C.h1post u hu; linarith
  · have := abs_le.1 (C.h2post r u h1 h2 h3); linarith [this.1, this.2]
  · unfold nxt; linarith
  · have := abs_le.1 C.bh1; linarith [this.1, this.2]

omit h g in
/-- Stage 1: at late cuts all timers are `0`. -/
theorem _root_.Orthant.Net.Good.stage1 (g : n.Good) : Ev n fun X _ t => ∀ k, X (.T k) t = 0 := by
  have hB := g.B0
  refine Ev.all fun k => (Ev.triv.step g (Q := fun X _ t => X (.T k) t = 0) ⟨100, by norm_num,
    fun X Y h r hr _ t ht hlt => ?_⟩).mono fun _ _ _ _ _ hh => hh.2
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((k : ℕ) + 1) / 25 := ⟨_, rfl⟩
  have hk : ((k : ℕ) : ℝ) + 1 ≤ 24 := by have := k.2; exact_mod_cast (by omega : (k : ℕ) + 1 ≤ 24)
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 24 / 25 := by rw [hκ]; linarith
  have e : ∀ {s t}, 0 ≤ s → s ≤ t → X (.T k) t - X (.T k) s =
      (Y (.T k) t - Y (.T k) s) + κ * (n.B * (Y .C1 t - Y .C1 s)) - (Y .C2 t - Y .C2 s) := fun hs hst => by
    have := h.eT k hs hst; rw [hκ]; linarith
  -- effect of one turn
  have tn : ∀ s, Cut X s → 0 < X .C1 s →
      X (.T k) (nxt n X s) ≤ max 0 (X (.T k) s - 1 / 25 * (n.B * X .C1 s)) := fun s hs hL => by
    obtain ⟨t1, t2, C, Cn, a1, a2, c2, c1, r2, l2, l1⟩ := h.turn_clock g hs hL
    have L0 : 0 < n.B * X .C1 s := by positivity
    have b1 := c1 _ ⟨a2, le_rfl⟩
    have b2 := c2 _ ⟨a1, le_rfl⟩
    have b3 := r2 t2 _ le_rfl a2 le_rfl
    have κL := mul_le_mul_of_nonneg_right κ1 L0.le
    refine (h.refl (.T k)).val_le hs.nn (a1.trans a2) ?_ fun u hu _ => ?_
    · refine le_trans ?_ (le_max_right _ _)
      have q := (h.refl (.T k)).eq _ _ hs.nn (a1.trans a2)
      have q' := e hs.nn (a1.trans a2)
      rw [b1, l1] at q'
      beta_reduce at q ⊢
      linarith
    · refine le_trans ?_ (le_max_left _ _)
      have hu0 := hs.nn.trans hu.1
      have q := (h.refl (.T k)).eq _ _ hu0 hu.2
      have q' := e hu0 hu.2
      beta_reduce at q ⊢
      rcases le_total t2 u with h' | h'
      · rw [b1, c1 u ⟨h', hu.2⟩, r2 u _ h' hu.2 le_rfl] at q'
        linarith [hu.2]
      · have m := mul_le_mul_of_nonneg_left (h.mono .C1 s u hs.nn hu.1) hB.le
        have := mul_le_mul_of_nonneg_left (by rw [b1]; linarith :
          n.B * (Y .C1 (nxt n X s) - Y .C1 u) ≤ n.B * X .C1 s) κ0
        rw [c2 u ⟨hu.1, h'⟩] at q'
        linarith
  refine h.stage g (r0 := r) (γ := 3 / 100) (fun t => X (.T k) t = 0) (X (.T k)) (by norm_num) hr ?_
    (fun s hs _ => h.nonneg _ _ hs.nn) (fun s hs _ _ => h.cwa _ hs.nn) (fun s _ _ _ h' => h')
    (fun s hs _ hL h0 => ?_) (fun s hs _ hL h0 => ?_) (fun s hs _ hL h0 => ?_) t ht ?_
  · have : {s | Cut X s ∧ X (.T k) s = 0} = {s | Cut X s} ∩ (Ici 0 ∩ X (.T k) ⁻¹' {0}) := by
      ext s; exact ⟨fun ⟨a, b⟩ => ⟨a, a.nn, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
    rw [this]
    exact h.closed_cut.inter ((h.contX _).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton)
  · have := tn s hs hL
    rw [h0, max_eq_left (by have : 0 < n.B * X .C1 s := by positivity
                            linarith)] at this
    exact le_antisymm this (h.nonneg _ _ (hs.nn.trans (h.lt_nxt g hL).le))
  · have := tn s hs hL
    have L0 : 0 < n.B * X .C1 s := by positivity
    rcases le_total 0 (X (.T k) s - 1 / 25 * (n.B * X .C1 s)) with h' | h'
    · rw [max_eq_right h'] at this; right; linarith
    · rw [max_eq_left h'] at this
      exact Or.inl (le_antisymm this (h.nonneg _ _ (hs.nn.trans (h.lt_nxt g hL).le)))
  · obtain ⟨ε, ε0, H⟩ := h.right_pos (.T k) hs.nn (lt_of_le_of_ne (h.nonneg _ _ hs.nn) (Ne.symm h0))
    refine ⟨ε, ε0, fun t ht h1 h2 => ?_⟩
    have q := e hs.nn h1.le
    have S := h.SS_ge g hs ht h1.le
    have S0 : 0 ≤ SS n Y s t := by linarith [S.1]
    have := mul_le_mul_of_nonneg_right κ1 S0
    rw [H t h1.le h2] at q
    change _ = _ + κ * SS n Y s t - _ at q
    linarith [S.2.2 hL]
  · have := h.le_tot (.T k) hr.nn; have := h.nonneg (.T k) r hr.nn; norm_num; linarith

/-- The timers are ordered once they have been `0` together. -/
theorem T_le (hr : Cut X r) (T0 : ∀ k, X (.T k) r = 0) (hrt : r ≤ t) (k : ℕ) (hk : k + 1 < 24) :
    X (.T ⟨k, by omega⟩) t ≤ X (.T ⟨k + 1, hk⟩) t := by
  have hB := g.B0
  have cmp : ∀ u, r ≤ u → u ≤ t → X (.T ⟨k, by omega⟩) u = 0 ∨ u = r →
      ((k : ℝ) + 1) / 25 * n.B * (Y .C1 t - Y .C1 u) - (Y .C2 t - Y .C2 u) ≤ X (.T ⟨k + 1, hk⟩) t :=
    fun u h1 h2 _ => by
      have u0 := hr.nn.trans h1
      have e := h.eT ⟨k + 1, hk⟩ u0 h2
      have m := h.mono (.T ⟨k + 1, hk⟩) u t u0 h2
      have p := h.nonneg (.T ⟨k + 1, hk⟩) u u0
      have q := mul_nonneg hB.le (sub_nonneg.2 (h.mono .C1 u t u0 h2))
      push_cast at e
      linarith
  have ex : ∀ {u}, r ≤ u → u ≤ t → _ := fun {u} h1 h2 => h.eT ⟨k, by omega⟩ (hr.nn.trans h1) h2
  refine (h.refl (.T ⟨k, by omega⟩)).val_le hr.nn hrt ?_ fun u hu hz => ?_
  · have q := (h.refl (.T ⟨k, by omega⟩)).eq _ _ hr.nn hrt
    have e := ex le_rfl hrt
    have c := cmp r le_rfl hrt (Or.inr rfl)
    rw [T0] at q e ⊢
    push_cast at e; linarith
  · have q := (h.refl (.T ⟨k, by omega⟩)).eq _ _ (hr.nn.trans hu.1) hu.2
    have e := ex hu.1 hu.2
    have c := cmp u hu.1 hu.2 (Or.inl hz)
    beta_reduce at q ⊢
    push_cast at e; linarith

/-- Lemma 4.5(a). -/
theorem q_anti (hr : Cut X r) (T0 : ∀ k, X (.T k) r = 0) (hrs : r ≤ s) (hst : s ≤ t) (k : ℕ) (hk : k < 24) :
    q Y (k + 1) t - q Y (k + 1) s ≤ q Y k t - q Y k s := by
  have hB := g.B0
  have hs := hr.nn.trans hrs
  rw [show k + 1 = ((⟨k, hk⟩ : Fin 24) : ℕ) + 1 from rfl, q_succ, q_succ]
  refine (h.refl (.T ⟨k, hk⟩)).push_le hs hst (sub_nonneg.2 (q_mono h k hs hst)) fun u hu hz => ?_
  have hu0 := hs.trans hu.1
  have ex := h.eT ⟨k, hk⟩ hs hu.1
  have eq := (h.refl (.T ⟨k, hk⟩)).eq _ _ hs hu.1
  have mq := q_mono h k hu0 hu.2
  have m1 := mul_nonneg hB.le (sub_nonneg.2 (h.mono .C1 s u hs hu.1))
  rw [hz] at ex eq
  push_cast at ex
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [q_zero 0 rfl, q_zero 0 rfl] at *
    have p := h.nonneg (.T ⟨0, hk⟩) s hs
    simp only [Nat.cast_zero, zero_add] at ex
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j < 24 := by omega
    have g1 : ∀ t, q Y (j + 1) t = Y (.T ⟨j, hj⟩) t := fun t => q_succ ⟨j, hj⟩ t
    rw [g1, g1] at mq ⊢
    have a1 := h.T_le g hr T0 (hrs.trans hu.1) j hk
    have a2 := h.T_le g hr T0 hrs j hk
    have a3 := h.nonneg (.T ⟨j, hj⟩) u hu0
    have e2 := h.eT ⟨j, hj⟩ hs hu.1
    rw [hz] at a1
    push_cast at ex e2
    linarith

theorem sg_le (hr : Cut X r) (T0 : ∀ k, X (.T k) r = 0) (hrs : r ≤ s) (hst : s ≤ t) (k : ℕ) (hk : k < 24) :
    sg Y k s ≤ sg Y k t := by
  have := h.q_anti g hr T0 hrs hst k hk
  rw [sg_def, sg_def]; linarith

omit g in
/-- Lemma 4.5(b). -/
theorem sg_cut (hs : 0 ≤ s) (hst : s ≤ t) (T0 : ∀ k, X (.T k) s = 0) (T1 : ∀ k, X (.T k) t = 0)
    (k : ℕ) (hk : k < 24) : sg Y k t - sg Y k s = SS n Y s t := by
  have key : ∀ k, k ≤ 24 → q Y k t - q Y k s = Y .C2 t - Y .C2 s - (k : ℝ) / 25 * SS n Y s t := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [q_zero 0 rfl, q_zero 0 rfl]; simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show j + 1 = ((⟨j, by omega⟩ : Fin 24) : ℕ) + 1 from rfl, q_succ, q_succ]
      have e := h.eT ⟨j, by omega⟩ hs hst
      rw [T0, T1] at e
      push_cast at e ⊢
      unfold SS; linarith
  have a := key k hk.le; have b := key (k + 1) hk
  rw [sg_def, sg_def]; push_cast at b; linarith

end Sol
end Orthant
