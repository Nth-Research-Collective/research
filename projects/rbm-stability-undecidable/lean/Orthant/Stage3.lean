import Orthant.Stage2

/-! # Stage 3: the sensors (Section 4.4 of the paper) -/

namespace Orthant
open Set Sol Filter Topology
variable {ι : Type} [Fintype ι] {n : Net ℝ ι}

theorem closed_of {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) :
    IsClosed {s | Cut X s ∧ 0 ≤ f s} := by
  have : {s | Cut X s ∧ 0 ≤ f s} = {s | Cut X s} ∩ (Ici 0 ∩ f ⁻¹' Ici 0) := by
    ext s; exact ⟨fun ⟨a, b⟩ => ⟨a, a.nn, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  rw [this]; exact h.closed_cut.inter (hf.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)

namespace TB
variable (d : TB n) (g : n.Good) (z : d.τ = 0 ∧ d.ν = 0) {j : ι} {r t : ℝ}
include z g

/-- If the read stores are `0` in the own reset interval, the sensor loses `λ L` there. -/
theorem rs_z {e : ℝ} (hs : ∀ i, n.w j i ≠ 0 → ∀ u ∈ Icc (d.σ (rsI (n.lev j))) (d.σ (rsI (n.lev j) + 1)),
    d.X (.s i) u = 0) (he : E n d.X j (d.σ (rsI (n.lev j))) ≤ e) :
    0 ≤ E n d.X j (d.σ (rsI (n.lev j) + 1)) ∧ E n d.X j (d.σ (rsI (n.lev j) + 1)) ≤ max 0 (e - n.lam * d.L) := by
  have i5 := rsI_lt (g.lev_lt j)
  have hle := d.S.le (rsI (n.lev j)) (by omega)
  have g2 := d.σ_ge (by omega : rsI (n.lev j) ≤ 25)
  have h0 := d.t20.trans g2
  have hl := g.lam0
  have Ez : ∀ u ∈ Icc (d.σ (rsI (n.lev j))) (d.σ (rsI (n.lev j) + 1)), E n d.X j u = d.X (.z j) u := fun u hu => by
    unfold E
    rw [Finset.sum_eq_zero fun i _ => by
      by_cases hw : n.w j i = 0
      · simp [hw]
      · rw [hs i hw u hu, mul_zero], sub_zero]
  rw [Ez _ ⟨hle, le_rfl⟩]
  rw [Ez _ ⟨le_rfl, hle⟩] at he
  refine ⟨d.h.nonneg _ _ (h0.trans hle), ?_⟩
  have inp : ∀ u ∈ Icc (d.σ (rsI (n.lev j))) (d.σ (rsI (n.lev j) + 1)), _ := fun u hu =>
    d.rs_sens g (j := j) (κ := 0) le_rfl hu.1 hu.2 le_rfl fun i hi => (hs i hi _ ⟨hle, le_rfl⟩).le
  simp only [mul_zero, z.2, add_zero, zero_sub] at inp
  refine (d.h.refl (.z j)).val_le h0 hle ?_ fun u hu _ => ?_
  · refine le_trans ?_ (le_max_right _ _)
    have q1 := inp _ ⟨le_rfl, hle⟩
    have q2 := (d.h.refl (.z j)).eq _ _ h0 hle
    rw [d.sg_step g z i5] at q1
    linarith
  · refine le_trans ?_ (le_max_left _ _)
    have q1 := inp u hu
    have q2 := (d.h.refl (.z j)).eq _ _ (h0.trans hu.1) hu.2
    have q3 := mul_nonneg hl.le (sub_nonneg.2 (d.sg_mono0 g z i5 (d.at2.trans (g2.trans hu.1)) hu.2 (d.σ_le (by omega))))
    linarith

/-- Sensors of positive level in a turn from a tidy state. -/
theorem E_gate (hT : Tidy n d.X d.a) (hL : n.B * d.X .C1 d.a = d.L) (hj : n.lev j ≠ 0) :
    E n d.X j d.t3 ≤ max 0 (E n d.X j d.a - d.L) := by
  have he := d.tidy_emp g z hT hL
  have G := d.gate_zero g z he 7 (by norm_num)
  obtain ⟨i1, i2, i3, i4, i5⟩ := intervals (j := j) (g.lev_lt j)
  obtain ⟨h1, h2, h3⟩ : upI (n.lev j) + 1 ≤ rsI (n.lev j) ∧ 1 ≤ n.lev j ∧ upI (n.lev j) + 2 ≤ rsI (n.lev j) := by
    rcases up_ne_rs g j with h' | h'
    · exact h'
    · exact absurd h'.1 hj
  have rd : ∀ i, n.w j i ≠ 0 → (n.lev i = 0 ∧ n.lev j = 1) ∨ (1 ≤ n.lev i ∧ n.lev i < n.lev j) := fun i hi => by
    have := g.reads j i hi; omega
  have oR : ∀ i, n.w j i ≠ 0 → rsI (n.lev i) + 1 ≤ rsI (n.lev j) := fun i hi => by
    rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [r1, r2]; decide
    · exact (order r1 r2 (g.lev_lt j)).2.2
  have aU := d.at2.trans (d.σ_ge (by omega : upI (n.lev j) ≤ 25))
  have e0 := hT.E0 j
  have q := d.quiet g z (j := j) aU (d.σ_le (by omega)) le_rfl (d.σ_mono (by omega) (by omega))
    (d.σ_mono (by omega) (by omega))
  rw [max_eq_right e0] at q
  have c := d.cycle g z (j := j) (fun i hi => Or.inl (by
    rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [r1, r2]; exact d.σ_mono (by decide) (by decide)
    · exact d.σ_mono (order r1 r2 (g.lev_lt j)).2.1 (rsI_lt (g.lev_lt i)).le.step))
    (Or.inl (d.σ_mono h3 (by omega)))
  have c3 := c.2.2 (e0.trans q.2.1)
  have q2 := (d.quiet_step g z (j := j) (d.σ_ge (by omega)) (d.σ_mono h3 (by omega)) (d.σ_le (by omega))
    (Or.inr (d.σ_mono (by omega) (by omega))) (Or.inl le_rfl)).2.2 (Or.inr (by rw [i3]))
  rw [max_eq_left (by linarith [c.2.1, q.2.1])] at q2
  have m1 : max (E n d.X j (d.σ (upI (n.lev j)))) (n.b j * d.L) ≤ max (E n d.X j d.a) (n.b j * d.L) :=
    max_le_max q.2.2 le_rfl
  have R := (d.rs_z g z (j := j) (e := max (E n d.X j d.a) (n.b j * d.L)) (fun i hi u hu => by
    rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [r2] at hu
      exact d.mem_zero g z r1 (he i) ((d.σ_mono (by decide) (by decide)).trans hu.1)
        (hu.2.trans (d.σ_mono (by decide) (by decide)))
    · exact (G i (by omega) (by have := g.lev_lt i; omega) u ((d.σ_mono (oR i hi) (by omega)).trans hu.1)
        (hu.2.trans (d.σ_le (by omega)))).1) (by linarith)).2
  have hle := d.S.le (rsI (n.lev j)) (by omega)
  have g2 := d.σ_ge (by omega : rsI (n.lev j) ≤ 25)
  have T := (d.own_off g (j := j) (g2.trans hle) (d.σ_le (by omega)) le_rfl
    (Or.inr (d.σ_mono (by omega) (by omega))) (Or.inr le_rfl)
    fun i hi => Or.inr ((d.σ_mono ((oR i hi).trans (Nat.le_succ _)) (by omega)))).2.2
    (Or.inr (d.σ_mono (by omega) (by omega)))
  rw [z.2, mul_zero, abs_nonpos_iff] at T
  have L0 := d.hL.le
  have l1 := mul_le_mul_of_nonneg_right (by linarith [g.lam2, g.Q2, g.b_le j] : n.b j + 1 ≤ n.lam) L0
  have l2 := mul_nonneg (g.b0 j) L0
  refine (by linarith : _ ≤ _).trans (max_le (le_max_left _ _) ?_)
  rcases max_cases (E n d.X j d.a) (n.b j * d.L) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact le_trans (by linarith) (le_max_right _ _)
  · exact le_trans (by linarith) (le_max_left _ _)

/-- Memory sensors in a turn from a tidy state. -/
theorem z_mem (hT : Tidy n d.X d.a) (hj : n.lev j = 0) :
    E n d.X j d.t3 ≤ max (max 0 (E n d.X j d.a - n.lam * d.L)) (n.b j * d.L) := by
  have e1 : upI (n.lev j) = 21 := by simp [hj, upI]
  have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
  have e3 : dnI (n.lev j) = 22 := by simp [hj, dnI]
  have rd : ∀ i, n.w j i ≠ 0 → n.lev i = 7 := fun i hi => by have := g.reads j i hi; omega
  have s321 := d.σ_mono (by norm_num : 3 ≤ 21) (by norm_num)
  have at2 := d.at2.trans (d.σ_ge (by norm_num : 2 ≤ 25))
  have o7 : ∀ r t, t ≤ d.σ 23 → ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t := fun r t h i hi => by
    rw [show rsI (n.lev i) = 23 by simp [rd i hi, rsI]]; exact Or.inl h
  have q := (d.quiet g z (j := j) at2 (d.σ_le (by norm_num)) (by rw [e1]; exact d.σ_mono (by norm_num) (by norm_num))
    (by rw [e2]) (by rw [e3]; exact d.σ_mono (by norm_num) (by norm_num))).2.2
  rw [max_eq_right (hT.E0 j)] at q
  have R := d.rs_z g z (j := j) (e := E n d.X j d.a) (fun i hi u hu => by
    have hi7 := rd i hi
    rw [e2] at hu
    have u3 : u ≤ d.σ 3 := hu.2
    have m : ∀ k, 3 ≤ k → k ≤ 25 → u ≤ d.σ k := fun k h1 h2 => u3.trans (d.σ_mono h1 h2)
    have q := (d.quiet g z (j := i) (at2.trans hu.1) (u3.trans (d.σ_le (by norm_num)))
      (m _ (by simp [hi7, upI]) (by simp [hi7, upI])) (m _ (by simp [hi7, rsI]) (by simp [hi7, rsI]))
      (m _ (by simp [hi7, dnI]) (by simp [hi7, dnI]))).1
    unfold Psi at q
    rw [hT.s0 i (by omega), max_eq_left (by linarith [hT.E0 i])] at q
    exact le_antisymm (by linarith) (d.h.nonneg _ _ (d.ha.trans (at2.trans hu.1)))) (by rw [e2]; exact q)
  rw [e2] at R
  change 0 ≤ E n d.X j (d.σ 3) ∧ E n d.X j (d.σ 3) ≤ _ at R
  have T := (d.own_off g (j := j) (d.σ_ge (by norm_num)) s321 (d.σ_le (by norm_num))
    (Or.inl (by rw [e1])) (Or.inr (by rw [e2])) (o7 _ _ (d.σ_mono (by norm_num) (by norm_num)))).2.2
    (Or.inl (by rw [e3]; exact d.σ_mono (by norm_num) (by norm_num)))
  rw [z.2, mul_zero, abs_nonpos_iff] at T
  have c := d.cycle g z (j := j) (fun i hi => o7 _ _ (by rw [e1]) i hi)
    (Or.inr (by rw [e1, e2]; exact s321))
  rw [e1] at c
  have E21 : E n d.X j (d.σ 21) = E n d.X j (d.σ 3) := by linarith
  rw [E21] at c
  have q := (d.quiet_step g z (j := j) (d.σ_ge (by norm_num : 21 + 2 ≤ 25)) (d.σ_le (by norm_num)) le_rfl
    (Or.inr (by rw [e1]; exact d.σ_mono (by norm_num) (by norm_num)))
    (Or.inr (by rw [e2]; exact d.σ_mono (by norm_num) (by norm_num)))).2.2 (Or.inr (by rw [e3]))
  rw [max_eq_left (by linarith [c.2.1, R.1]), add_zero] at q
  exact q.trans ((c.2.2 R.1).trans (max_le_max R.2 le_rfl))

end TB

/-- At a tidy cut, sensors equal the quantities `E_j`. -/
theorem Tidy.z_eq {X : Crd ι → ℝ → ℝ} (g : n.Good) {s : ℝ} (hT : Tidy n X s) {j : ι}
    (hj : n.lev j ≠ 1 ∨ ∀ i, X (.s i) s = 0) : E n X j s = X (.z j) s := by
  unfold E
  rw [Finset.sum_eq_zero fun i _ => ?_, sub_zero]
  by_cases hw : n.w j i = 0
  · simp [hw]
  · rcases hj with hj | hj
    · rw [hT.s0 i (by have := g.reads j i hw; omega), mul_zero]
    · rw [hj, mul_zero]

theorem Tidy.zero {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) {s : ℝ} (hT : Tidy n X s) (hs : 0 ≤ s) (hL : X .C1 s = 0) (i : ι) :
    X (.s i) s = 0 := by
  by_cases hj : n.lev i = 0
  · have := hT.mem i hj
    rw [hL] at this
    exact le_antisymm (by linarith) (h.nonneg _ _ hs)
  · exact hT.s0 i hj

/-- Stage 3: late cuts are `0`-clean. -/
theorem Net.Good.stage3 (g : n.Good) : Ev n fun X _ t => (∀ k, X (.T k) t = 0) ∧ Clean n X t 0 := by
  have hB := g.B0; have hQ := g.Q2; have hbS := g.bS0
  have hl1 : 1 ≤ n.lam := by linarith [g.lam2]
  -- the decrease at cuts with `C1 = 0`
  have dec : ∀ X Y, Fl n X Y → ∀ r, Cut X r →
      (∀ t, Cut X t → r ≤ t → (∀ k, X (.T k) t = 0) ∧ Tidy n X t) → ∀ j s, Cut X s → r ≤ s → X .C1 s = 0 →
      0 < E n X j s → ∃ ε > 0, ∀ t, Cut X t → s < t → t ≤ s + ε → E n X j t ≤ E n X j s - 1 * SS n Y s t :=
    fun X Y h r _ P j s hs hrs hL hE => by
      have H := P s hs hrs
      rw [H.2.z_eq g (Or.inr (H.2.zero h hs.nn hL))] at hE
      obtain ⟨ε, ε0, HY⟩ := h.right_pos (.z j) hs.nn hE
      refine ⟨ε, ε0, fun t ht h1 h2 => ?_⟩
      have sg := h.sg_cut hs.nn h1.le H.1 (P t ht (hrs.trans h1.le)).1
      have e := h.eE j hs.nn h1.le
      rw [HY t h1.le h2, sg _ (TB.rsI_lt (g.lev_lt j)), sg _ (TB.upI_lt (g.lev_lt j)),
        sg _ (TB.dnI_lt (g.lev_lt j))] at e
      simp only [sub_zero, mul_zero, Finset.sum_const_zero, sub_self, zero_add, zero_sub] at e
      have S := (h.SS_ge g hs ht h1.le).1
      have := mul_le_mul_of_nonneg_right hl1 (by linarith : 0 ≤ SS n Y s t)
      linarith
  have tb : ∀ X Y, Fl n X Y → ∀ r, Cut X r →
      (∀ t, Cut X t → r ≤ t → (∀ k, X (.T k) t = 0) ∧ Tidy n X t) → ∀ s, Cut X s → r ≤ s → 0 < X .C1 s →
      (∀ j, n.lev j ≠ 0 → E n X j (nxt n X s) ≤ max 0 (E n X j s - n.B * X .C1 s)) ∧
      ∀ j, n.lev j = 0 → E n X j (nxt n X s) ≤ max (max 0 (E n X j s - n.lam * (n.B * X .C1 s))) (n.b j * (n.B * X .C1 s)) :=
    fun X Y h r _ P s hs hrs hL => by
      have H := P s hs hrs
      obtain ⟨d, rfl, rfl, rfl, dL, z1, z2, d3⟩ := h.mkTB g hs hL H.1
      rw [← d3, ← dL]
      exact ⟨fun j hj => d.E_gate g ⟨z1, z2⟩ H.2 dL.symm hj, fun j hj => d.z_mem g ⟨z1, z2⟩ H.2 hj⟩
  have Ez : ∀ X Y, Fl n X Y → ∀ j r, 0 ≤ r → E n X j r ≤ X (.z j) r := fun X Y h j r hr => by
    have : 0 ≤ ∑ i, n.w j i * X (.s i) r := Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (h.nonneg _ _ hr)
    unfold E; linarith
  have A : ∀ j, Ev n fun X _ t => n.lev j ≠ 0 → E n X j t = 0 := fun j => by
    refine (g.stage2.step g (Q := fun X _ t => n.lev j ≠ 0 → E n X j t = 0) ⟨3, by norm_num,
      fun X Y h r hr P t ht hlt hj => ?_⟩).mono fun _ _ _ _ _ hh => hh.2
    have P0 := fun s hs hrs => (P s hs hrs).2.E0 j
    refine h.stage g (r0 := r) (γ := 1) (fun t => E n X j t = 0) (E n X j) one_pos hr ?_ P0
      (fun s hs _ _ => (cont_E h j s hs.nn).mono fun _ hu => hu.nn) (fun s _ _ _ h' => h')
      (fun s hs hrs hL h0 => ?_) (fun s hs hrs hL h0 => ?_)
      (fun s hs hrs hL h0 => dec X Y h r hr P j s hs hrs hL (lt_of_le_of_ne (P0 s hs hrs) (Ne.symm h0))) t ht ?_
    · have : {s | Cut X s ∧ E n X j s = 0} = {s | Cut X s ∧ 0 ≤ E n X j s} ∩ {s | Cut X s ∧ 0 ≤ -E n X j s} := by
        ext s; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, b.ge⟩, a, by linarith⟩, fun ⟨⟨a, b⟩, _, c⟩ => ⟨a, by linarith⟩⟩
      rw [this]; exact (closed_of h _ (cont_E h j)).inter (closed_of h _ (cont_E h j).neg)
    all_goals try
      obtain ⟨_, _, _, C, _⟩ := h.turn0 g hs hL
      have Cn := P0 _ C (hrs.trans (h.lt_nxt g hL).le)
      have L0 : 0 < n.B * X .C1 s := by positivity
      have := (tb X Y h r hr P s hs hrs hL).1 j hj
    · rw [h0, max_eq_left (by linarith)] at this; exact le_antisymm this Cn
    · rcases le_total 0 (E n X j s - n.B * X .C1 s) with q | q
      · rw [max_eq_right q] at this; right; linarith
      · rw [max_eq_left q] at this; left; exact le_antisymm this Cn
    · have a1 := h.le_tot (.z j) hr.nn; have a2 := Ez X Y h j r hr.nn; norm_num; linarith
  have M : ∀ j, Ev n fun X _ t => n.lev j = 0 → X (.z j) t ≤ n.Q * (n.B * X .C1 t) := fun j => by
    refine (g.stage2.step g (Q := fun X _ t => n.lev j = 0 → X (.z j) t ≤ n.Q * (n.B * X .C1 t)) ⟨3, by norm_num,
      fun X Y h r hr P t ht hlt hj => ?_⟩).mono fun _ _ _ _ _ hh => hh.2
    have EZ := fun s hs hrs => (P s hs hrs).2.z_eq g (j := j) (Or.inl (by omega))
    have P0 := fun s hs hrs => (P s hs hrs).2.E0 j
    refine h.stage g (r0 := r) (γ := 1) (fun t => X (.z j) t ≤ n.Q * (n.B * X .C1 t)) (E n X j) one_pos hr ?_ P0
      (fun s hs _ _ => (cont_E h j s hs.nn).mono fun _ hu => hu.nn) (fun s hs hrs hL h' => ?_)
      (fun s hs hrs hL h0 => ?_) (fun s hs hrs hL h0 => ?_)
      (fun s hs hrs hL h0 => dec X Y h r hr P j s hs hrs hL ?_) t ht ?_
    · have : {s | Cut X s ∧ X (.z j) s ≤ n.Q * (n.B * X .C1 s)} =
          {s | Cut X s ∧ 0 ≤ n.Q * (n.B * X .C1 s) - X (.z j) s} := by ext s; simp
      rw [this]
      exact closed_of h _ ((continuousOn_const.mul (continuousOn_const.mul (h.contX _))).sub (h.contX _))
    · rw [hL] at h'
      exact le_antisymm (by rw [EZ s hs hrs]; linarith) (P0 s hs hrs)
    all_goals try
      obtain ⟨_, _, _, C, _⟩ := h.turn0 g hs hL
      have L0 : 0 < n.B * X .C1 s := by positivity
      have q := (tb X Y h r hr P s hs hrs hL).2 j hj
      have hn := mul_le_mul_of_nonneg_left (h.L_nxt g hs hL) hB.le
      have ez := EZ _ C (hrs.trans (h.lt_nxt g hL).le)
      have es := EZ s hs hrs
      have bb : n.b j * (n.B * X .C1 s) ≤ n.Q * (n.B * X .C1 (nxt n X s)) := by
        have a1 : n.b j * (n.B * X .C1 s) ≤ n.bS * (n.B * X .C1 s) := mul_le_mul_of_nonneg_right (g.b_le j) L0.le
        have a2 := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ n.Q)
        have a3 : n.Q * (n.B * (X .C1 s / 2)) = n.B * X .C1 s + n.bS * (n.B * X .C1 s) := by unfold Net.Q; ring
        linarith
    · have : E n X j s - n.lam * (n.B * X .C1 s) ≤ 0 := by
        have := mul_le_mul_of_nonneg_right (by linarith [g.lam2] : n.Q ≤ n.lam) L0.le
        rw [es]; linarith
      rw [max_eq_left this, max_eq_right (mul_nonneg (g.b0 j) L0.le), ez] at q
      exact q.trans bb
    · rcases max_cases (max 0 (E n X j s - n.lam * (n.B * X .C1 s))) (n.b j * (n.B * X .C1 s)) with ⟨e, h1⟩ | ⟨e, h1⟩
      · have b0 := mul_nonneg (g.b0 j) L0.le
        rcases max_cases 0 (E n X j s - n.lam * (n.B * X .C1 s)) with ⟨e', h2⟩ | ⟨e', h2⟩
        · left; rw [e, e', ez] at q; rw [e'] at h1; linarith
        · right; rw [e, e'] at q
          have := mul_le_mul_of_nonneg_right hl1 L0.le
          linarith
      · left; rw [e, ez] at q; exact q.trans bb
    · rw [EZ s hs hrs]; rw [hL] at h0; exact not_le.1 (by simpa using h0)
    · have a1 := h.le_tot (.z j) hr.nn; have a2 := Ez X Y h j r hr.nn; norm_num; linarith
  have all := (Ev.all (κ := Option (ι ⊕ ι)) (P := fun k => match k with
    | none => fun X _ t => (∀ k, X (.T k) t = 0) ∧ Tidy n X t
    | some (.inl j) => fun X _ t => n.lev j ≠ 0 → E n X j t = 0
    | some (.inr j) => fun X _ t => n.lev j = 0 → X (.z j) t ≤ n.Q * (n.B * X .C1 t))
    (by rintro (_ | j | j); exacts [g.stage2, A j, M j]))
  refine all.mono fun X Y h t ht hh => ?_
  have h0 := hh none
  have C1 := mul_nonneg hB.le (h.nonneg .C1 t ht.nn)
  refine ⟨h0.1, ht.c0.le, ht.c2.le, fun k => (h0.1 k).le, fun j hj => ⟨(h0.2.s0 j hj).le, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
  · rw [(hh (some (.inl j)) : n.lev j ≠ 0 → E n X j t = 0) hj, abs_zero]
  · refine (h0.2.mem j hj).trans (mul_le_mul_of_nonneg_right ?_ C1)
    have := g.b_le j; unfold Net.Q; linarith
  · exact (hh (some (.inr j)) : n.lev j = 0 → _) hj

end Orthant
