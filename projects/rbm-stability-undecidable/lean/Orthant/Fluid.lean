import Orthant.Stage3

/-! # Stages 4 and 5 and Theorem 4.1 of the paper: fluid paths of a mortal network reach zero -/

namespace Orthant
open Set Sol Filter Topology
variable {ι : Type} [Fintype ι] {n : Net ℝ ι}

/-- The number `G` of equation (6). -/
noncomputable def Net.G (n : Net ℝ ι) : ℝ := 1 / 2 + n.M * (n.η + n.phi n.b)

/-- Sequences `(L_k, x_k)` as in equation (6). Only the entries of memory gates matter. -/
structure Acc (n : Net ℝ ι) (Ls : ℕ → ℝ) (xs : ℕ → ι → ℝ) : Prop where
  pos : ∀ k, 0 < Ls k
  nn : ∀ k j, 0 ≤ xs k j
  next : ∀ k j, n.lev j = 0 → xs (k + 1) j = n.F (Ls k) (xs k) j
  grow : ∀ k, Ls (k + 1) ≤ n.G * Ls k

/-- `x` has memory `0`. -/
def Mz (n : Net ℝ ι) (x : ι → ℝ) : Prop := ∀ j, n.lev j = 0 → x j = 0

/-- The network is mortal. -/
def Mortal (n : Net ℝ ι) : Prop := ∃ m, ∀ Ls xs, Acc n Ls xs → Mz n (xs m)

namespace Net.Good
variable (g : n.Good)
include g

theorem G_ge : 1 / 2 ≤ n.G := by
  have : 0 ≤ n.phi n.b := Finset.sum_nonneg fun j _ => mul_nonneg (g.φ0 j) (g.b0 j)
  have := mul_nonneg (by linarith [g.Mpos] : 0 ≤ n.M) (by linarith [g.ηpos] : 0 ≤ n.η + n.phi n.b)
  unfold Net.G; linarith

omit g in
/-- An admissible sequence from every start. -/
theorem adm (g : n.Good) (L : ℝ) (hL : 0 < L) (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ Ls xs, Acc n Ls xs ∧ Ls 0 = L ∧ xs 0 = x ∧ ∀ k, Ls k = L / 2 ^ k := by
  let xs : ℕ → ι → ℝ := fun k => Nat.rec x (fun k y => n.F (L / 2 ^ k) y) k
  have pos : ∀ k : ℕ, 0 < L / 2 ^ k := fun k => by positivity
  refine ⟨fun k => L / 2 ^ k, xs, ⟨pos, fun k j => ?_, fun k j _ => rfl, fun k => ?_⟩, by simp, rfl, fun _ => rfl⟩
  · cases k with
    | zero => exact hx j
    | succ k => exact le_max_left _ _
  · have := mul_le_mul_of_nonneg_right g.G_ge (pos k).le
    refine le_trans (le_of_eq ?_) this
    rw [pow_succ]; field_simp

/-- The memory `0` is preserved. -/
theorem F_zero (hm : Mortal n) (L : ℝ) (hL : 0 < L) (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (h0 : Mz n x) : Mz n (n.F L x) := by
  obtain ⟨m, hm⟩ := hm
  -- a sequence whose `m`-th memory is `0` and whose `m`-th length is `L`
  obtain ⟨Ls, xs, A, -, x0, hLs⟩ := g.adm (L * 2 ^ m) (by positivity) x hx
  have e1 := hm Ls xs A
  have e2 := hm (fun k => Ls (k + 1)) (fun k => xs (k + 1)) ⟨fun k => A.pos _, fun k => A.nn _, fun k => A.next _, fun k => A.grow _⟩
  intro j hj
  have e3 := A.next m j hj
  rw [e2 j hj, hLs, mul_div_cancel_right₀ _ (by positivity)] at e3
  -- `F` depends on the memory only
  have key : ∀ p i, n.gv L x p i = n.gv L (xs m) p i := fun p => by
    induction p with
    | zero => intro i; by_cases hi : n.lev i = 0
              · simp [Net.gv, hi, h0 i hi, e1 i hi]
              · simp [Net.gv, hi]
    | succ p ih => intro i; by_cases hi : n.lev i = 0
                   · simp [Net.gv, hi, h0 i hi, e1 i hi]
                   · simp [Net.gv, hi, ih]
  rw [e3]
  simp only [Net.F, Net.val, key]

end Net.Good

/-- After `k` turns from `(L, x)` the memory is `0`, for every admissible sequence. -/
def Dead (n : Net ℝ ι) (L : ℝ) (x : ι → ℝ) (k : ℕ) : Prop :=
  ∀ Ls xs, Acc n Ls xs → Ls 0 = L → xs 0 = x → Mz n (xs k)

/-- The memory stores and all other stores as a vector. -/
def mv (X : Crd ι → ℝ → ℝ) (t : ℝ) : ι → ℝ := fun j => X (.s j) t

/-- One turn from a `0`-clean cut, exactly: the map `Φ` of the paper. -/
theorem Net.Good.fluid_turn (g : n.Good) {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) {s : ℝ} (hs : Cut X s) (hL : 0 < X .C1 s)
    (hc : Clean n X s 0) :
    n.B * X .C1 (nxt n X s) = n.B * X .C1 s / 2 + n.M * max 0 (n.η * (n.B * X .C1 s)
      + n.phi (n.F (n.B * X .C1 s) (mv X s)) - n.phi (mv X s) - X .c s) ∧
    (∀ j, n.lev j = 0 → X (.s j) (nxt n X s) = n.F (n.B * X .C1 s) (mv X s) j) ∧
    X .c (nxt n X s) = max 0 (X .c s + n.phi (mv X s) - n.phi (n.F (n.B * X .C1 s) (mv X s))
      - n.η * (n.B * X .C1 s)) := by
  obtain ⟨K, hK, HK⟩ := g.turn
  have hB := g.B0
  have L0 : 0 < n.B * X .C1 s := by positivity
  obtain ⟨b, H⟩ := HK X Y _ h s 0 0 hs.nn le_rfl le_rfl L0 hc osc0 (by simpa using L0.le)
  have cb : Cut X b := by
    have b0 : 0 ≤ b := by linarith [H.time.1, hs.nn]
    have c1 := H.clean.C0; have c2 := H.clean.C2
    rw [mul_zero] at c1 c2
    exact ⟨b0, le_antisymm c1 (h.nonneg _ _ b0), le_antisymm c2 (h.nonneg _ _ b0)⟩
  have e : b = nxt n X s := by
    have t2 := H.time2
    rw [add_zero, mul_zero, add_zero] at t2
    refine le_antisymm t2 ?_
    by_contra hlt
    exact h.no_cut g hs hL cb (by linarith [H.time.1]) (not_le.1 hlt)
  subst e
  have a1 := H.len; have a2 := H.mem; have a3 := H.back
  simp only [add_zero, mul_zero, abs_nonpos_iff] at a1 a2 a3
  exact ⟨by change _ = _ + n.M * max 0 (_ + n.phi (n.F _ fun j => X (.s j) s) - n.phi (fun j => X (.s j) s) - _)
            linarith, fun j hj => by have := a2 j hj; change _ = n.F _ (fun j => X (.s j) s) j; linarith,
    by change _ = max 0 (_ + n.phi (fun j => X (.s j) s) - n.phi (n.F _ fun j => X (.s j) s) - _); linarith⟩

theorem Net.Good.phi0 (g : n.Good) {x : ι → ℝ} (hx : Mz n x) : n.phi x = 0 :=
  Finset.sum_eq_zero fun j _ => by
    by_cases hφ : n.φ j = 0
    · simp [hφ]
    · rw [hx j (g.φmem j hφ), mul_zero]

/-- Stage 4: the memory of late cuts is `0`. -/
theorem Net.Good.stage4 (g : n.Good) (hm : Mortal n) :
    Ev n fun X _ t => ((∀ k, X (.T k) t = 0) ∧ Clean n X t 0) ∧ Mz n (mv X t) := by
  classical
  have hB := g.B0; have hG := g.G_ge
  have hm' := hm
  obtain ⟨m, hm⟩ := hm
  have D : ∀ L x, ∃ k, Dead n L x k := fun L x => ⟨m, fun Ls xs A _ _ => hm Ls xs A⟩
  let ρ : ℝ → (ι → ℝ) → ℕ := fun L x => Nat.find (D L x)
  have ρm : ∀ L x, ρ L x ≤ m := fun L x => Nat.find_min' (D L x) fun Ls xs A _ _ => hm Ls xs A
  have G2 : 1 ≤ 2 * n.G := by linarith
  refine g.stage3.step g ⟨3 / (1 / 2) * ((2 * n.G) ^ m * n.B), by positivity, fun X Y h r hr P t ht hlt => ?_⟩
  let V : ℝ → ℝ := fun s => (2 * n.G) ^ ρ (n.B * X .C1 s) (mv X s) * (n.B * X .C1 s)
  have V1 : ∀ s, 0 ≤ s → V s ≤ (2 * n.G) ^ m * (n.B * X .C1 s) := fun s hs =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G2 (ρm _ _)) (mul_nonneg hB.le (h.nonneg _ _ hs))
  have V0 : ∀ s, 0 ≤ s → 0 ≤ V s := fun s hs => mul_nonneg (by positivity) (mul_nonneg hB.le (h.nonneg _ _ hs))
  have z0 : ∀ s, Cut X s → r ≤ s → X .C1 s = 0 → Mz n (mv X s) := fun s hs hrs hL j hj => by
    have := ((P s hs hrs).2.mem j hj).1
    rw [hL, mul_zero, mul_zero] at this
    exact le_antisymm this (h.nonneg _ _ hs.nn)
  refine h.stage g (r0 := r) (γ := 1 / 2) (fun s => Mz n (mv X s)) V (by norm_num) hr ?_ (fun s hs _ => V0 s hs.nn)
    (fun s hs _ hL => ?_) (fun s hs _ hL _ => ?_) (fun s hs hrs hL h0 => ?_) (fun s hs hrs hL h0 => ?_)
    (fun s hs hrs hL h0 => absurd (z0 s hs hrs hL) h0) t ht ?_
  · let f : ι → ℝ → ℝ := fun j s => if n.lev j = 0 then -X (.s j) s else 0
    have hf : ∀ j, ContinuousOn (f j) (Ici 0) := fun j => by
      by_cases hj : n.lev j = 0
      · simp only [f, hj, if_true]; exact (h.contX _).neg
      · simp only [f, hj, if_false]; exact continuousOn_const
    have : {s | Cut X s ∧ Mz n (mv X s)} = {s | Cut X s} ∩ ⋂ j, {s | Cut X s ∧ 0 ≤ f j s} := by
      ext s
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
      refine ⟨fun ⟨a, T⟩ => ⟨a, fun j => ⟨a, ?_⟩⟩, fun ⟨a, H⟩ => ⟨a, fun j hj => ?_⟩⟩
      · by_cases hj : n.lev j = 0
        · simp only [f, hj, if_true]; have := T j hj; unfold mv at this; linarith
        · simp only [f, hj, if_false]; exact le_rfl
      · have := (H j).2
        simp only [f, hj, if_true] at this
        exact le_antisymm (by unfold mv; linarith) (h.nonneg _ _ a.nn)
    rw [this]
    exact h.closed_cut.inter (isClosed_iInter fun j => closed_of h _ (hf j))
  · have Vs : V s = 0 := by simp only [V, hL, mul_zero]
    have c : ContinuousWithinAt (fun s => (2 * n.G) ^ m * (n.B * X .C1 s)) {s | Cut X s} s :=
      continuousWithinAt_const.mul (continuousWithinAt_const.mul (h.cwa _ hs.nn))
    unfold ContinuousWithinAt at c ⊢
    beta_reduce at c
    rw [Vs]; rw [hL, mul_zero, mul_zero] at c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
      (eventually_nhdsWithin_of_forall fun u hu => V0 u hu.nn) (eventually_nhdsWithin_of_forall fun u hu => V1 u hu.nn)
  · simp only [V, hL, mul_zero]
  · have F := (g.fluid_turn h hs hL (P s hs hrs).2).2.1
    intro j hj
    change X (.s j) _ = 0
    rw [F j hj]
    exact g.F_zero hm' _ (by positivity) _ (fun j => h.nonneg _ _ hs.nn) h0 j hj
  · right
    have L0 : 0 < n.B * X .C1 s := by positivity
    obtain ⟨F1, F2, -⟩ := g.fluid_turn h hs hL (P s hs hrs).2
    have hn := (hs.nn.trans (h.lt_nxt g hL).le)
    have L1 : 0 < n.B * X .C1 (nxt n X s) := by have := h.L_nxt g hs hL; have : 0 < X .C1 (nxt n X s) := by linarith
                                                positivity
    have LG : n.B * X .C1 (nxt n X s) ≤ n.G * (n.B * X .C1 s) := by
      have a1 : n.phi (n.F (n.B * X .C1 s) (mv X s)) ≤ n.phi n.b * (n.B * X .C1 s) := by
        unfold Net.phi; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left (g.F_le (n.B * X .C1 s) (mv X s) L0.le (fun j => h.nonneg _ _ hs.nn) j) (g.φ0 j)
        linarith
      have a2 : 0 ≤ n.phi (mv X s) := Finset.sum_nonneg fun j _ => mul_nonneg (g.φ0 j) (h.nonneg _ _ hs.nn)
      have a3 := h.nonneg .c s hs.nn
      have a4 : 0 ≤ n.phi n.b := Finset.sum_nonneg fun j _ => mul_nonneg (g.φ0 j) (g.b0 j)
      have a5 := g.ηpos
      have a6 : max 0 (n.η * (n.B * X .C1 s) + n.phi (n.F (n.B * X .C1 s) (mv X s)) - n.phi (mv X s) - X .c s) ≤
          (n.η + n.phi n.b) * (n.B * X .C1 s) := max_le (by positivity) (by linarith)
      have a7 := mul_le_mul_of_nonneg_left a6 (by linarith [g.Mpos] : 0 ≤ n.M)
      rw [F1]; unfold Net.G; linarith
    -- the rank falls
    have rk : ρ (n.B * X .C1 (nxt n X s)) (mv X (nxt n X s)) + 1 ≤ ρ (n.B * X .C1 s) (mv X s) := by
      have sp := Nat.find_spec (D (n.B * X .C1 s) (mv X s))
      change Dead n _ _ (ρ (n.B * X .C1 s) (mv X s)) at sp
      rcases hk : ρ (n.B * X .C1 s) (mv X s) with _ | k
      · rw [hk] at sp
        obtain ⟨Ls, xs, A, e1, e2, -⟩ := g.adm _ L0 (mv X s) fun j => h.nonneg _ _ hs.nn
        have := sp Ls xs A e1 e2
        rw [e2] at this; exact absurd this h0
      · rw [hk] at sp
        refine Nat.succ_le_succ (Nat.find_min' _ fun Ls xs A e1 e2 => ?_)
        refine sp (fun i => Nat.casesOn i (n.B * X .C1 s) Ls) (fun i => Nat.casesOn i (mv X s) xs)
          ⟨fun i => ?_, fun i j => ?_, fun i j hj => ?_, fun i => ?_⟩ rfl rfl
        · cases i; exacts [L0, A.pos _]
        · cases i; exacts [h.nonneg _ _ hs.nn, A.nn _ _]
        · cases i
          · change xs 0 j = _; rw [e2]; exact F2 j hj
          · exact A.next _ j hj
        · cases i
          · change Ls 0 ≤ _; rw [e1]; exact LG
          · exact A.grow _
    have p1 : (2 * n.G) ^ ρ (n.B * X .C1 (nxt n X s)) (mv X (nxt n X s)) * (2 * n.G) ≤
        (2 * n.G) ^ ρ (n.B * X .C1 s) (mv X s) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ G2 rk
    have p2 : 1 ≤ (2 * n.G) ^ ρ (n.B * X .C1 s) (mv X s) := one_le_pow₀ G2
    have p3 : 0 ≤ (2 * n.G) ^ ρ (n.B * X .C1 (nxt n X s)) (mv X (nxt n X s)) := by positivity
    have q1 := mul_le_mul_of_nonneg_left LG p3
    have q2 := mul_le_mul_of_nonneg_right p1 L0.le
    have q3 := mul_le_mul_of_nonneg_right p2 L0.le
    simp only [V]
    linarith
  · have a := V1 r hr.nn
    have b := mul_le_mul_of_nonneg_left (h.le_tot .C1 hr.nn) hB.le
    have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2 * n.G) ^ m)
    norm_num at hlt ⊢
    linarith

namespace Sol
variable {X Y : Crd ι → ℝ → ℝ} (h : Fl n X Y) (g : n.Good) {s t : ℝ}
include h g

/-- Before a cut `u` with `C1 u > 0` there is no accumulation of cuts. -/
theorem prev (hs : Cut X s) (ht : Cut X t) (hst : s < t) (hL : 0 < X .C1 t) :
    ∃ p, Cut X p ∧ s ≤ p ∧ p < t ∧ 0 < X .C1 p ∧ nxt n X p = t := by
  have hB := g.B0
  let A : Set ℝ := {u | Cut X u ∧ s ≤ u ∧ u < t}
  have sA : s ∈ A := ⟨hs, le_rfl, hst⟩
  have bA : BddAbove A := ⟨t, fun u hu => hu.2.2.le⟩
  have lub := isLUB_csSup ⟨s, sA⟩ bA
  have acl := lub.mem_closure ⟨s, sA⟩
  generalize sSup A = p at lub acl
  have pC : Cut X p := (h.closed_cut.closure_subset_iff.2 fun u (hu : u ∈ A) => hu.1) acl
  have sp : s ≤ p := lub.1 sA
  have pt : p < t := by
    refine lt_of_le_of_ne (lub.2 fun u hu => hu.2.2.le) fun e => ?_
    subst e
    have ev : ∀ᶠ u in 𝓝[{t | Cut X t}] p, X .C1 p / 2 < X .C1 u ∧ p - X .C1 p / 2 < u :=
      ((h.cwa .C1 pC.nn).eventually (lt_mem_nhds (by linarith))).and
        (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by linarith)))
    obtain ⟨U, hU, hUo⟩ := mem_nhdsWithin.1 ev
    obtain ⟨u, uU, uA⟩ := mem_closure_iff.1 acl U hU hUo.1
    obtain ⟨p1, p2⟩ := hUo.2 ⟨uU, uA.1⟩
    refine h.no_cut g uA.1 (by linarith) pC uA.2.2 ?_
    unfold nxt; nlinarith
  have pos : 0 < X .C1 p := by
    refine lt_of_le_of_ne (h.nonneg _ _ pC.nn) fun e => ?_
    obtain ⟨u, u1, u2, u3⟩ := g.cut_right h pC e.symm (sub_pos.2 pt)
    exact absurd (lub.1 (⟨u1, sp.trans u2.le, by linarith⟩ : u ∈ A)) (not_le.2 u2)
  obtain ⟨_, _, _, C, _⟩ := h.turn0 g pC pos
  have hn := h.lt_nxt g pos
  refine ⟨p, pC, sp, pt, pos, le_antisymm ?_ ?_⟩
  · by_contra hlt; exact h.no_cut g pC pos ht pt (not_le.1 hlt)
  · by_contra hlt
    exact absurd (lub.1 (⟨C, sp.trans hn.le, not_le.1 hlt⟩ : nxt n X p ∈ A)) (not_le.2 hn)

/-- If the regulator of the backlog is constant, `C1` stays `0` at cuts. -/
theorem C1_zero (hs : Cut X s) (h0 : X .C1 s = 0) (ht : Cut X t) (hst : s < t)
    (hy : ∀ u, s ≤ u → u ≤ t → Y .c u = Y .c s) : X .C1 t = 0 := by
  by_contra hne
  have pos : 0 < X .C1 t := lt_of_le_of_ne (h.nonneg _ _ ht.nn) (Ne.symm hne)
  have hB := g.B0
  -- going back `k` turns multiplies `C1` by `2 ^ k`
  have back : ∀ k : ℕ, ∃ p, Cut X p ∧ s ≤ p ∧ p ≤ t ∧ X .C1 p = 2 ^ k * X .C1 t := fun k => by
    induction k with
    | zero => exact ⟨t, ht, hst.le, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨u, u1, u2, u3, u4⟩ := ih
      have u5 : 0 < X .C1 u := by rw [u4]; positivity
      have su : s < u := lt_of_le_of_ne u2 fun e => by rw [← e, h0] at u5; exact lt_irrefl _ u5
      obtain ⟨p, p1, p2, p3, p4, p5⟩ := h.prev g hs u1 su u5
      refine ⟨p, p1, p2, p3.le.trans u3, ?_⟩
      obtain ⟨t1, t2, C, -, -⟩ := h.turn0 g p1 p4
      have e := C.next
      rw [p5] at e
      have h2 : p ≤ t2 := C.h1.trans C.h2
      have h3 := C.h3
      rw [p5] at h3
      rw [hy u u2 u3, hy t2 (p2.trans h2) (h3.trans u3)] at e
      simp only [add_zero, mul_zero, sub_self, abs_nonpos_iff] at e
      have : n.B * (2 * X .C1 u) = n.B * X .C1 p := by linarith
      rw [← mul_left_cancel₀ hB.ne' this, u4, pow_succ]; ring
  obtain ⟨K, hK, G⟩ := g.growth
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K * (t - s) / X .C1 t) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p, p1, p2, p3, p4⟩ := back k
  have := G X Y h .C1 s p hs.nn p2
  rw [h0, p4] at this
  rw [div_lt_iff₀ pos] at hk
  have := mul_le_mul_of_nonneg_left (by linarith : p - s ≤ t - s) hK
  linarith

end Sol

/-- Stage 5: at late cuts everything is `0`. -/
theorem Net.Good.stage5 (g : n.Good) (hm : Mortal n) : Ev n fun X _ t => ∀ i, X i t = 0 := by
  have hB := g.B0; have hM := g.Mpos; have hη := g.ηpos; have Mη := g.Mη
  have η1 : n.η ≤ 1 / 10 := by rw [← Mη]; nlinarith
  refine ((g.stage4 hm).step g (Q := fun X _ t => X .C1 t = 0 ∧ X .c t = 0) ⟨3 / n.η * (n.B + 1), by positivity,
    fun X Y h r hr P t ht hlt => ?_⟩).mono fun X Y h t ht hh i => ?_
  · have tn : ∀ s, Cut X s → r ≤ s → 0 < X .C1 s →
        n.B * X .C1 (nxt n X s) + X .c (nxt n X s) ≤ n.B * X .C1 s + X .c s - n.η * (n.B * X .C1 s) := fun s hs hrs hL => by
      have L0 : 0 < n.B * X .C1 s := by positivity
      obtain ⟨F1, F2, F3⟩ := g.fluid_turn h hs hL (P s hs hrs).1.2
      have z1 := g.phi0 (P s hs hrs).2
      have z2 : n.phi (n.F (n.B * X .C1 s) (mv X s)) = 0 :=
        g.phi0 (g.F_zero hm _ L0 _ (fun j => h.nonneg _ _ hs.nn) (P s hs hrs).2)
      rw [z1, z2] at F1 F3
      have c0 := h.nonneg .c s hs.nn
      have ηL := mul_nonneg hη.le L0.le
      have a1 : max 0 (n.η * (n.B * X .C1 s) + 0 - 0 - X .c s) ≤ n.η * (n.B * X .C1 s) := max_le ηL (by linarith)
      have a2 : max 0 (X .c s + 0 - 0 - n.η * (n.B * X .C1 s)) ≤ X .c s := max_le c0 (by linarith)
      have a3 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ n.M)
      have a5 : n.M * (n.η * (n.B * X .C1 s)) = 1 / 10 * (n.B * X .C1 s) := by rw [← mul_assoc, Mη]
      rw [a5] at a3
      have a4 := mul_le_mul_of_nonneg_right η1 L0.le
      rw [F1, F3]; linarith
    refine h.stage g (r0 := r) (γ := n.η) (fun s => X .C1 s = 0 ∧ X .c s = 0) (fun s => n.B * X .C1 s + X .c s) hη hr ?_
      (fun s hs _ => add_nonneg (mul_nonneg hB.le (h.nonneg _ _ hs.nn)) (h.nonneg _ _ hs.nn))
      (fun s hs _ _ => (continuousWithinAt_const.mul (h.cwa _ hs.nn)).add (h.cwa _ hs.nn))
      (fun s _ _ _ h' => by rw [h'.1, h'.2]; ring)
      (fun s _ _ hL h0 => absurd h0.1 hL.ne') (fun s hs hrs hL _ => Or.inr (tn s hs hrs hL))
      (fun s hs hrs hL h0 => ?_) t ht ?_
    · have : {s | Cut X s ∧ X .C1 s = 0 ∧ X .c s = 0} =
          {s | Cut X s ∧ 0 ≤ -X .C1 s} ∩ {s | Cut X s ∧ 0 ≤ -X .c s} := by
        ext s
        refine ⟨fun ⟨a, b, c⟩ => ⟨⟨a, by linarith⟩, a, by linarith⟩, fun ⟨⟨a, b⟩, _, c⟩ => ⟨a, ?_, ?_⟩⟩
        · exact le_antisymm (by linarith) (h.nonneg _ _ a.nn)
        · exact le_antisymm (by linarith) (h.nonneg _ _ a.nn)
      rw [this]; exact (closed_of h _ (h.contX _).neg).inter (closed_of h _ (h.contX _).neg)
    · have c0 : 0 < X .c s := lt_of_le_of_ne (h.nonneg _ _ hs.nn) fun e => h0 ⟨hL, e.symm⟩
      obtain ⟨ε, ε0, H⟩ := h.right_pos .c hs.nn c0
      refine ⟨ε, ε0, fun t ht h1 h2 => ?_⟩
      have z := h.C1_zero g hs hL ht h1 fun u u1 u2 => H u u1 (u2.trans h2)
      have e := h.ec hs.nn h1.le
      have P1 := P s hs hrs; have P2 := P t ht (hrs.trans h1.le)
      rw [H t h1.le h2, h.sg_cut hs.nn h1.le P1.1.1 P2.1.1 _ (TB.rsI_lt (by norm_num))] at e
      have s0 : ∑ j, n.φ j * ((X (.s j) t - X (.s j) s) - (0 - 0)) = 0 :=
        g.phi0 (x := fun j => (X (.s j) t - X (.s j) s) - (0 - 0)) fun j hj => by
          have a1 : X (.s j) s = 0 := P1.2 j hj
          have a2 : X (.s j) t = 0 := P2.2 j hj
          beta_reduce; rw [a1, a2]; ring
      rw [s0] at e
      rw [hL, z]; linarith
    · have a := h.le_tot .C1 hr.nn; have b := h.le_tot .c hr.nn
      have q := mul_le_mul_of_nonneg_left a hB.le
      have q2 := mul_le_mul_of_nonneg_left (by linarith : n.B * X .C1 r + X .c r ≤ (n.B + 1) * tot X r)
        (by positivity : 0 ≤ 3 / n.η)
      linarith
  · obtain ⟨⟨⟨T0, Cl⟩, M0⟩, C1, c0⟩ := hh
    have s0 : ∀ j, X (.s j) t = 0 := fun j => by
      by_cases hj : n.lev j = 0
      · exact M0 j hj
      · exact le_antisymm (Cl.gate j hj).1 (h.nonneg _ _ ht.nn)
    have z0 : ∀ j, X (.z j) t = 0 := fun j => by
      by_cases hj : n.lev j = 0
      · have := (Cl.mem j hj).2
        rw [C1, mul_zero, mul_zero] at this
        exact le_antisymm this (h.nonneg _ _ ht.nn)
      · have := (Cl.gate j hj).2
        rw [abs_nonpos_iff] at this
        unfold E at this
        rw [Finset.sum_eq_zero fun i _ => by rw [s0, mul_zero], sub_zero] at this
        exact this
    cases i with
    | C0 => exact ht.c0
    | C1 => exact C1
    | C2 => exact ht.c2
    | T k => exact T0 k
    | z j => exact z0 j
    | s j => exact s0 j
    | c => exact c0

/-- Theorem 4.1: fluid paths of a mortal network reach `0` in a time proportional to the size of the start. -/
theorem fluid_stable (g : n.Good) (hm : Mortal n) :
    ∃ K, 0 ≤ K ∧ ∀ X Y, Fl n X Y → ∀ t, 0 ≤ t → K * tot X 0 ≤ t → ∀ i, X i t = 0 := by
  obtain ⟨K, hK, H⟩ := g.stage5 hm
  obtain ⟨Kc, hKc, HC⟩ := g.cut_near
  obtain ⟨G, hG, HG⟩ := g.growth
  obtain ⟨k, hk⟩ : ∃ k, k = K + 1 + 3 * Kc * (1 + G * (K + 1)) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  refine ⟨k, k0.le, fun X Y h t ht hlt i => ?_⟩
  have T0 := h.tot0 le_rfl
  rcases ht.eq_or_lt with rfl | tpos
  · -- the start is `0`
    have : tot X 0 = 0 := le_antisymm (by nlinarith) T0
    exact le_antisymm ((h.le_tot i le_rfl).trans this.le) (h.nonneg _ _ le_rfl)
  obtain ⟨u, hu⟩ : ∃ u, u = t / k := ⟨_, rfl⟩
  have tu : t = k * u := by rw [hu]; field_simp
  have u0 : 0 < u := by rw [hu]; positivity
  have Tu : tot X 0 ≤ u := by rw [tu] at hlt; exact le_of_mul_le_mul_left hlt k0
  have s0 : 0 ≤ (K + 1) * u := by positivity
  obtain ⟨r, r1, r2, r3⟩ := HC X Y h _ s0
  have b : ∀ i, X i ((K + 1) * u) ≤ (1 + G * (K + 1)) * u := fun i => by
    have := HG X Y h i 0 _ le_rfl s0; have := h.le_tot i le_rfl; rw [sub_zero] at *; linarith
  have q := mul_le_mul_of_nonneg_left (by linarith [b .C0, b .C1, b .C2] : X .C0 ((K + 1) * u) + X .C1 ((K + 1) * u)
    + X .C2 ((K + 1) * u) ≤ 3 * ((1 + G * (K + 1)) * u)) hKc
  have rt : r ≤ t := by rw [tu, hk]; linarith
  have rl : K * tot X 0 < r := by have := mul_le_mul_of_nonneg_left Tu hK; linarith
  -- the last cut before `t`
  obtain ⟨a, aA, ha⟩ := (isCompact_Icc.inter_left h.closed_cut).exists_isGreatest ⟨r, r1, le_rfl, rt⟩
  have Z := H X Y h a aA.1 (rl.trans_le aA.2.1)
  rcases aA.2.2.eq_or_lt with e | hat
  · rw [← e]; exact Z i
  · obtain ⟨v, v1, v2, v3⟩ := g.cut_right h aA.1 (Z .C1) (sub_pos.2 hat)
    exact absurd (ha ⟨v1, aA.2.1.trans v2.le, by linarith⟩) (not_le.2 v2)

end Orthant
