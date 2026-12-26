import Orthant.LevelsB

/-! # The turn lemma (Proposition 3.2 of the paper) -/

namespace Orthant
open Set Finset

/-- `∑ φ_j x_j`. -/
def Net.phi {ι : Type} [Fintype ι] (n : Net ℝ ι) (x : ι → ℝ) : ℝ := ∑ j, n.φ j * x j

theorem Net.Good.phi_le {ι : Type} [Fintype ι] {n : Net ℝ ι} (g : n.Good) {x y : ι → ℝ} {κ : ℝ}
    (h : ∀ j, n.lev j = 0 → x j ≤ y j + κ) : n.phi x ≤ n.phi y + n.φS * κ := by
  unfold Net.phi Net.φS
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hφ : n.φ j = 0
  · simp [hφ]
  · have := mul_le_mul_of_nonneg_left (h j (g.φmem j hφ)) (g.φ0 j); linarith

/-- A clean state, Definition 3.1. The data are `L = B C_1`, the memory stores and the backlog. -/
structure Clean {ι : Type} [Fintype ι] (n : Net ℝ ι) (X : Crd ι → ℝ → ℝ) (t τ : ℝ) : Prop where
  C0 : X .C0 t ≤ τ
  C2 : X .C2 t ≤ τ
  T : ∀ k, X (.T k) t ≤ τ
  gate : ∀ j, n.lev j ≠ 0 → X (.s j) t ≤ τ ∧ |Sol.E n X j t| ≤ τ
  mem : ∀ j, n.lev j = 0 → X (.s j) t ≤ n.Q * (n.B * X .C1 t) ∧ X (.z j) t ≤ n.Q * (n.B * X .C1 t)

namespace TB
open Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} (d : TB n) (g : n.Good) {r t : ℝ}

/-- The store content seen by the backlog. -/
def P (d : TB n) (t : ℝ) : ℝ := n.phi fun j => d.X (.s j) t

include g
theorem ec' (h1 : d.a ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3) :
    |d.X .c t - d.X .c r - (d.Y .c t - d.Y .c r) + (d.P t - d.P r)
      + n.η * (sg d.Y 23 t - sg d.Y 23 r)| ≤ (1 + n.φS) * d.ν := by
  have e1 := d.h.ec (d.ha.trans h1) h2
  have Nb := fun i => abs_le.1 (d.hN' h1 h3 i r t le_rfl h2 le_rfl)
  have e2 : ∑ j, n.φ j * ((d.X (.s j) t - d.X (.s j) r) - (d.N (.s j) t - d.N (.s j) r)) =
      (d.P t - d.P r) - n.phi (fun j => d.N (.s j) t - d.N (.s j) r) := by
    unfold P Net.phi
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 := g.phi_le (x := fun j => d.N (.s j) t - d.N (.s j) r) (y := fun _ => 0) (κ := d.ν)
    fun j _ => by linarith [(Nb (.s j)).2]
  have e4 := g.phi_le (y := fun j => d.N (.s j) t - d.N (.s j) r) (x := fun _ => 0) (κ := d.ν)
    fun j _ => by linarith [(Nb (.s j)).1]
  have z : n.phi (fun _ => 0) = 0 := by simp [Net.phi]
  rw [z] at e3 e4
  rw [e2] at e1
  have rs : rsI 7 = 23 := rfl
  rw [rs] at e1
  have := Nb .c
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- The memory during the turn, as seen by the backlog. -/
theorem P_bounds : ∃ K, 0 ≤ K ∧ ∀ d : TB n, Cl d → K * d.e ≤ d.L →
    (∀ u ∈ Icc d.a (d.σ 21), d.P u ≤ n.phi d.x + K * d.e) ∧
    (∀ u ∈ Icc (d.σ 21) d.t3, d.P u ≤ n.phi (n.F d.L d.x) + K * d.e) ∧
    (∀ u ∈ Icc (d.σ 23) d.t3, n.phi (n.F d.L d.x) - K * d.e ≤ d.P u) ∧
    (∀ u ∈ Icc (d.σ 3) d.t3, d.P u - K * d.ν ≤ d.P d.t3) := by
  obtain ⟨Km, hKm0, hKm⟩ := L2 g
  obtain ⟨K5, hK50, hK5⟩ := L5 g
  have hw := g.wS0; have hK := K30 g; have hφ := g.φS0
  obtain ⟨k1, hk1⟩ : ∃ k, k = 10 * (1 + n.wS) * n.K3 := ⟨_, rfl⟩
  have k10 : 0 ≤ k1 := by rw [hk1]; positivity
  refine ⟨(1 + n.φS) * (Km + K5 + k1 + 10 * n.K3), by positivity, fun d hc small => ?_⟩
  have he := d.e0; have hν := d.hν
  have hsum : Km + K5 + k1 + 10 * n.K3 ≤ (1 + n.φS) * (Km + K5 + k1 + 10 * n.K3) := by
    have : 0 ≤ Km + K5 + k1 + 10 * n.K3 := by positivity
    nlinarith
  have hsum' : n.φS * (Km + K5 + k1 + 10 * n.K3) ≤ (1 + n.φS) * (Km + K5 + k1 + 10 * n.K3) := by
    have : 0 ≤ Km + K5 + k1 + 10 * n.K3 := by positivity
    nlinarith
  have q1 := d.mono_e hsum
  have q2 := d.mono_e hsum'
  have q3 := d.mono_ν hsum'
  have a1 : 0 ≤ Km * d.e := by positivity
  have a2 : 0 ≤ K5 * d.e := by positivity
  have a3 : 0 ≤ k1 * d.e := by positivity
  have a4 : 0 ≤ n.K3 * d.e := by positivity
  have b1 : 0 ≤ Km * d.ν := by positivity
  have b2 : 0 ≤ K5 * d.ν := by positivity
  have b3 : 0 ≤ k1 * d.ν := by positivity
  have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
  have Kmν := d.νeK hKm0
  have κ0 : 0 ≤ (Km + K5 + k1 + 10 * n.K3) * d.e := by positivity
  have κ1 : 0 ≤ (Km + K5 + k1 + 10 * n.K3) * d.ν := by positivity
  have M1 : ∀ j, n.lev j = 0 → ∀ u, d.a ≤ u → u ≤ d.σ 2 → d.X (.s j) u ≤ d.x j + k1 * d.e :=
    fun j hj u h1 h2 => by have := (abs_le.1 (d.L1mem g hc hj h1 h2).1).2; rw [hk1]; linarith
  have at2 := d.at2.trans (d.σ_ge (by norm_num : 2 ≤ 25))
  have M5 := hK5 d hc (by linarith)
  have so : ∀ j, n.lev j = 0 → ∀ u v, d.σ 3 ≤ u → u ≤ v → v ≤ d.t3 →
      d.X (.s j) u - n.K3 * d.ν ≤ d.X (.s j) v := fun j hj u v h1 h2 h3 => by
    have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
    have := (d.s_out g (j := j) ((d.σ_ge (by norm_num)).trans h1) h2 h3 (Or.inr (by rw [e2]; exact h1))).1
    have := mul_le_mul_of_nonneg_right (ops_facts g).1 hν
    linarith
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have := g.phi_le (x := fun j => d.X (.s j) u) (y := d.x) (κ := (Km + K5 + k1 + 10 * n.K3) * d.e) fun j hj => by
      have xj := d.x0 j
      rcases le_total u (d.σ 2) with h | h
      · linarith [M1 j hj u hu.1 h]
      · rcases le_total u (d.σ 3) with h' | h'
        · have rd : ∀ i, n.w j i ≠ 0 → n.lev i = 7 := fun i hi => by have := g.reads j i hi; omega
          have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
          have o7 : ∀ r, ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r u := fun r i hi => by
            rw [show rsI (n.lev i) = 23 by simp [rd i hi, rsI]]
            exact Or.inl (h'.trans (d.σ_mono (by norm_num) (by norm_num)))
          have h0 := d.t20.trans (d.σ_ge (by norm_num : 2 ≤ 25))
          have hDl : 0 ≤ n.D - n.lam := by linarith [g.D_ge', g.Q2]
          have key : ∀ v, d.σ 2 ≤ v → v ≤ u → d.X (.s j) u - d.X (.s j) v - (d.Y (.s j) u - d.Y (.s j) v) ≤
              7 * n.K3 * d.ν := fun v h1 h2 => by
            have e1 := d.rs_store g (j := j) (by rw [e2]; exact h1) h2 (by rw [e2]; exact h') (o7 v)
            have e3 := mul_le_mul_of_nonneg_left (d.sg_mono g (by norm_num : 2 < 24)
              ((d.σ_ge (by norm_num)).trans h1) h2 (h'.trans (d.σ_le (by norm_num)))) hDl
            rw [e2] at e1
            have hKν : 0 ≤ n.K2 * d.ν := mul_nonneg (by linarith [g.K2_pos]) d.hν
            have e4 := mul_nonneg g.lam0.le hKν
            have e5 := mul_le_mul_of_nonneg_right (ops_facts g).1 d.hν
            linarith
          have := (d.h.refl (.s j)).val_le (M := d.x j + k1 * d.e + 7 * n.K3 * d.ν) h0 h (by
            have e1 := key _ le_rfl h
            have e3 := (d.h.refl (.s j)).eq _ _ h0 h
            have e4 := M1 j hj _ at2 le_rfl
            beta_reduce at e3 ⊢; linarith) fun v hv _ => by
              have e1 := key v hv.1 hv.2
              have e3 := (d.h.refl (.s j)).eq _ _ (h0.trans hv.1) hv.2
              beta_reduce at e3 ⊢; linarith
          linarith
        · have := (hKm d hc (by linarith) j hj u h' hu.2).1
          linarith
    unfold P; linarith
  · have := g.phi_le (x := fun j => d.X (.s j) u) (y := n.F d.L d.x) (κ := (Km + K5 + k1 + 10 * n.K3) * d.e) fun j hj => by
      rcases le_total u (d.σ 23) with h | h
      · have e1 := so j hj u _ ((d.σ_mono (by norm_num) (by norm_num)).trans hu.1) h (d.σ_le (by norm_num))
        have e2 := (abs_le.1 (M5 j hj _ le_rfl (d.σ_le (by norm_num))).1).2
        linarith
      · have e2 := (abs_le.1 (M5 j hj u h hu.2).1).2
        linarith
    unfold P; linarith
  · have := g.phi_le (y := fun j => d.X (.s j) u) (x := n.F d.L d.x) (κ := (Km + K5 + k1 + 10 * n.K3) * d.e) fun j hj => by
      have e2 := (abs_le.1 (M5 j hj u hu.1 hu.2).1).1
      linarith
    unfold P; linarith
  · have := g.phi_le (y := fun j => d.X (.s j) d.t3) (x := fun j => d.X (.s j) u) (κ := (Km + K5 + k1 + 10 * n.K3) * d.ν) fun j hj => by
      have e2 := so j hj u _ hu.1 hu.2 le_rfl
      have : 0 ≤ n.K3 * d.ν := by positivity
      linarith
    unfold P; linarith

set_option maxHeartbeats 1600000 in
/-- The turn lemma for a turn with given phase ends. -/
theorem turn : ∃ K, 1 ≤ K ∧ ∀ d : TB n, Cl d → K * d.e ≤ d.L →
    let A := n.phi (n.F d.L d.x); let X0 := n.phi d.x; let c := d.X .c d.a
    Clean n d.X d.t3 (K * d.ν) ∧ d.L / 4 ≤ n.B * d.X .C1 d.t3 ∧
    |n.B * d.X .C1 d.t3 - (d.L / 2 + n.M * max 0 (n.η * d.L + A - X0 - c))| ≤ K * d.e ∧
    (∀ j, n.lev j = 0 → |d.X (.s j) d.t3 - n.F d.L d.x j| ≤ K * d.e) ∧
    |d.X .c d.t3 - max 0 (c + X0 - A - n.η * d.L)| ≤ K * d.e ∧
    (c + X0 - A - n.η * d.L ≤ -(K * d.e) → d.X .c d.t3 ≤ K * d.ν) ∧
    ∀ u ∈ Icc d.a d.t3, d.L / K ≤ d.X .C0 u + d.X .C1 u + d.X .C2 u := by
  obtain ⟨Kp, hKp0, hKp⟩ := P_bounds g
  obtain ⟨K4, hK40, hK4⟩ := L4 g 7 (by norm_num)
  obtain ⟨K5, hK50, hK5⟩ := L5 g
  have hw := g.wS0; have hK3 := K30 g; have hφ := g.φS0; have hη := g.ηpos; have hB := g.B_ge
  have hK2 := g.K2_pos; have hK1 := g.K1_ge; have hM := g.Mpos; have hM' := g.M_le; have hQ := g.Q2
  have hMc := g.Mc0; have hbS := g.bS0
  have hkc := kc1 g
  have hK10 : 0 ≤ n.K1 := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 4 * Kp + 40 * n.η * n.K2 + 4 * (1 + n.φS) + n.Mc * n.K1 + n.kc := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨K, hKd⟩ : ∃ K, K = 8 * n.B * n.K1 + 8 * n.B + 100 * n.Q * (n.K1 + 2 * k + K5 + n.wS * K4 + n.K2 + 1)
      + Kp + K4 + K5 + n.K2 + 1 := ⟨_, rfl⟩
  have pos1 : 0 ≤ n.K1 + 2 * k + K5 + n.wS * K4 + n.K2 + 1 := by positivity
  have pos2 : 200 * (n.K1 + 2 * k + K5 + n.wS * K4 + n.K2 + 1) ≤
      100 * n.Q * (n.K1 + 2 * k + K5 + n.wS * K4 + n.K2 + 1) := by nlinarith
  have pos3 : 0 ≤ n.B * n.K1 := by positivity
  have pos4 : 0 ≤ n.wS * K4 := by positivity
  refine ⟨K, by rw [hKd]; linarith, fun d hc small => ?_⟩
  intro A X0 c
  have he := d.e0; have hν := d.hν; have hνe := d.νe; have hL := d.hL
  have K0 : 0 ≤ K := by rw [hKd]; linarith
  have le_e : ∀ {k'}, k' ≤ K → k' * d.e ≤ K * d.e := fun h => d.mono_e h
  have le_ν : ∀ {k'}, k' ≤ K → k' * d.ν ≤ K * d.ν := fun h => d.mono_ν h
  have smKp : Kp * d.e ≤ d.L := (le_e (by rw [hKd]; linarith)).trans small
  have smK4 : K4 * d.e ≤ d.L := (le_e (by rw [hKd]; linarith)).trans small
  have smK5 : K5 * d.e ≤ d.L := (le_e (by rw [hKd]; linarith)).trans small
  obtain ⟨P1, P2, P3, P4⟩ := hKp d hc smKp
  have at2 := d.at2
  have at3 : d.a ≤ d.t3 := at2.trans d.C.h3
  have a30 : 0 ≤ d.t3 := d.ha.trans at3
  have σ23 := d.σ_ge (by norm_num : 23 ≤ 25)
  have σ23' := d.σ_le (by norm_num : 23 ≤ 25)
  have σ24' := d.σ_le (by norm_num : 24 ≤ 25)
  have l23 := d.S.le 23 (by norm_num)
  have K2ν := d.νeK (by linarith : 0 ≤ n.K2)
  have K2e : 0 ≤ n.K2 * d.e := by positivity
  have K2ν0 : 0 ≤ n.K2 * d.ν := by positivity
  -- the signal `rs_7`
  have R1 : ∀ u, d.a ≤ u → u ≤ d.σ 23 → |sg d.Y 23 u - sg d.Y 23 d.a| ≤ 2 * n.K2 * d.e := fun u h1 h2 => by
    rcases le_total u d.t2 with h | h
    · have q0 : n.K2 * (d.τ + d.ν) = n.K2 * d.e := rfl
      exact (d.S.pre 23 _ _ le_rfl h1 h).trans (by linarith)
    · have q1 := abs_le.1 (d.S.pre 23 _ _ le_rfl at2 le_rfl)
      have q2 := abs_le.1 (d.S.off 23 (by norm_num) _ _ le_rfl h (h2.trans σ23') (Or.inl h2))
      have : d.e = d.τ + d.ν := rfl
      rw [← this] at q1
      rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have R2 : |sg d.Y 23 d.t3 - sg d.Y 23 (d.σ 23) - d.L| ≤ 27 * n.K2 * d.e := by
    have q1 := abs_le.1 (d.sg_total g (by norm_num : 23 < 24))
    have q2 := abs_le.1 (d.S.off 23 (by norm_num) (d.σ 24) d.t3 (σ23.trans l23) σ24' le_rfl (Or.inr le_rfl))
    have : d.e = d.τ + d.ν := rfl
    rw [← this] at q1
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have R2' := abs_le.1 R2
  have R1' := abs_le.1 (R1 _ (at2.trans σ23) le_rfl)
  have η1 : ∀ {p q : ℝ}, p ≤ q → n.η * p ≤ n.η * q := fun h => mul_le_mul_of_nonneg_left h hη.le
  have ηL : 0 ≤ n.η * d.L := by positivity
  have ηK2 : 0 ≤ n.η * (n.K2 * d.e) := by positivity
  have ηK2ν : n.η * (n.K2 * d.ν) ≤ n.η * (n.K2 * d.e) := η1 K2ν
  have φν : (1 + n.φS) * d.ν ≤ (1 + n.φS) * d.e := by gcongr
  have φe : 0 ≤ (1 + n.φS) * d.e := by positivity
  have φν0 : 0 ≤ (1 + n.φS) * d.ν := by positivity
  have Kpe : 0 ≤ Kp * d.e := by positivity
  have Kpν : 0 ≤ Kp * d.ν := by positivity
  have McK : 0 ≤ n.Mc * n.K1 * d.e := by positivity
  have kce : 0 ≤ n.kc * d.e := by positivity
  have McKν : 0 ≤ n.Mc * n.K1 * d.ν := by positivity
  have kcν : 0 ≤ n.kc * d.ν := by positivity
  have ηK2ν0 : 0 ≤ n.η * (n.K2 * d.ν) := by positivity
  have ke : k * d.e = 4 * (Kp * d.e) + 40 * (n.η * (n.K2 * d.e)) + 4 * ((1 + n.φS) * d.e)
      + n.Mc * n.K1 * d.e + n.kc * d.e := by rw [hk]; ring
  have kν : k * d.ν = 4 * (Kp * d.ν) + 40 * (n.η * (n.K2 * d.ν)) + 4 * ((1 + n.φS) * d.ν)
      + n.Mc * n.K1 * d.ν + n.kc * d.ν := by rw [hk]; ring
  have Pa : d.P d.a = X0 := rfl
  have hA : n.phi (n.F d.L d.x) = A := rfl
  have hX0 : n.phi d.x = X0 := rfl
  have hcd : d.X .c d.a = c := rfl
  have c0 : 0 ≤ c := d.h.nonneg _ _ d.ha
  have c30 := d.h.nonneg .c _ a30
  rw [hX0] at P1
  rw [hA] at P2 P3
  have P3' := P3 d.t3 ⟨σ23', le_rfl⟩
  have σ321 := d.σ_mono (by norm_num : 3 ≤ 21) (by norm_num)
  have σ2123 := d.σ_mono (by norm_num : 21 ≤ 23) (by norm_num)
  have e3 := abs_le.1 (d.ec' g le_rfl at3 le_rfl)
  rw [Pa, hcd] at e3
  have Rt3 : |sg d.Y 23 d.t3 - sg d.Y 23 d.a - d.L| ≤ 29 * (n.K2 * d.e) := by
    rw [abs_le]; constructor <;> linarith
  have Rt3' := abs_le.1 Rt3
  have ηt1 := η1 Rt3'.1
  have ηt2 := η1 Rt3'.2
  have P2' := P2 d.t3 ⟨σ2123.trans σ23', le_rfl⟩
  -- the regulator of the backlog
  have Yl : n.η * d.L + A - X0 - c - k * d.e ≤ d.Y .c d.t3 - d.Y .c d.a := by linarith [e3.1]
  have Yu : d.Y .c d.t3 - d.Y .c d.a ≤ max 0 (n.η * d.L + A - X0 - c) + k * d.e := by
    have m0 := le_max_left 0 (n.η * d.L + A - X0 - c)
    have m1 := le_max_right 0 (n.η * d.L + A - X0 - c)
    refine push_le' (d.h.refl .c) d.ha at3 (by linarith) fun u hu hz => ?_
    have e4 := abs_le.1 (d.ec' g le_rfl hu.1 hu.2)
    rw [Pa, hcd, hz] at e4
    rcases le_total u (d.σ 21) with h | h
    · have q1 := P1 u ⟨hu.1, h⟩
      have q2 := η1 (abs_le.1 (R1 u hu.1 (h.trans σ2123))).2
      linarith [e4.2]
    · have q1 := P2 u ⟨h, hu.2⟩
      rcases le_total u (d.σ 23) with h' | h'
      · have q2 := η1 (abs_le.1 (R1 u hu.1 h')).2
        linarith [e4.2]
      · have q3 := d.sg_mono g (by norm_num : 23 < 24) (σ23.trans h') hu.2 le_rfl
        have q2 := η1 (by linarith : sg d.Y 23 u - sg d.Y 23 d.a ≤ d.L + 32 * (n.K2 * d.e))
        linarith [e4.2]
  have Yp : 0 ≤ d.Y .c d.t2 - d.Y .c d.a ∧ d.Y .c d.t2 - d.Y .c d.a ≤ k * d.e := by
    refine ⟨sub_nonneg.2 (d.h.mono _ _ _ d.ha at2), ?_⟩
    have q1 := d.h.yc_le g hν (d.hN' le_rfl d.C.h3) d.ha at2
    have q2 := mul_le_mul_of_nonneg_left d.C.h2pre hMc
    have : d.e = d.τ + d.ν := rfl
    rw [← this] at q2
    have q3 : n.kc * d.ν ≤ n.kc * d.e := by gcongr
    unfold Net.kc at q3
    unfold Net.kc at ke
    linarith
  have Y0 := d.h.mono .c d.a d.t3 d.ha at3
  -- the next length
  obtain ⟨W, hW⟩ : ∃ W, W = max 0 (n.η * d.L + A - X0 - c) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact le_max_left _ _
  have k0e : 0 ≤ k * d.e := by positivity
  have Wl : W - k * d.e ≤ d.Y .c d.t3 - d.Y .c d.a := by
    have : W ≤ d.Y .c d.t3 - d.Y .c d.a + k * d.e := by
      rw [hW]; exact max_le (by linarith) (by linarith)
    linarith
  rw [← hW] at Yu
  have nx := abs_le.1 d.C.next
  have : d.e = d.τ + d.ν := rfl
  rw [← this] at nx
  have M1 := mul_le_mul_of_nonneg_left (by linarith [Yp.1, Yp.2] : W - 2 * (k * d.e) ≤ d.Y .c d.t3 - d.Y .c d.t2)
    (by linarith : 0 ≤ n.M)
  have M2 := mul_le_mul_of_nonneg_left (by linarith [Yp.1, Yp.2] : d.Y .c d.t3 - d.Y .c d.t2 ≤ W + k * d.e)
    (by linarith : 0 ≤ n.M)
  have Mk : n.M * (k * d.e) ≤ 7 / 5 * (k * d.e) := mul_le_mul_of_nonneg_right hM' k0e
  have K1e0 : 0 ≤ n.K1 * d.e := by positivity
  have len : |n.B * d.X .C1 d.t3 - (d.L / 2 + n.M * W)| ≤ (n.K1 + 3 * k) * d.e := by
    rw [abs_le]; constructor <;> linarith
  have K5e0 : 0 ≤ K5 * d.e := by positivity
  have wKe0 : 0 ≤ n.wS * K4 * d.e := by positivity
  have sm2 : 100 * n.Q * ((n.K1 + 2 * k + K5 + n.wS * K4 + n.K2 + 1) * d.e) ≤ d.L := by
    refine le_trans (le_of_eq (by ring)) ((le_e (k' := 100 * n.Q *
      (n.K1 + 2 * k + K5 + n.wS * K4 + n.K2 + 1)) (by rw [hKd]; linarith)).trans small)
  obtain ⟨y, hy⟩ : ∃ y, y = (n.K1 + 2 * k + K5 + n.wS * K4 + n.K2 + 1) * d.e := ⟨_, rfl⟩
  rw [← hy] at sm2
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have ye : y = n.K1 * d.e + 2 * (k * d.e) + K5 * d.e + n.wS * K4 * d.e + n.K2 * d.e + d.e := by rw [hy]; ring
  have Qy : 2 * y ≤ n.Q * y := mul_le_mul_of_nonneg_right hQ y0
  have len' := abs_le.1 len
  have MW : 0 ≤ n.M * W := by positivity
  have L4 : d.L / 2 - 2 * y ≤ n.B * d.X .C1 d.t3 := by linarith
  have M5 := fun j hj => hK5 d hc smK5 j hj d.t3 σ23' le_rfl
  have G4 := fun j hj => hK4 d hc smK4 j hj (by have := g.lev_lt j; omega) d.t3
    (d.σ_le (by have := rsI_lt (g.lev_lt j); omega)) le_rfl
  have QL : n.Q * (d.L / 2 - 2 * y) ≤ n.Q * (n.B * d.X .C1 d.t3) :=
    mul_le_mul_of_nonneg_left L4 (by linarith)
  have Q2L : n.Q * (d.L / 2) = d.L + n.bS * d.L := by unfold Net.Q; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d.C.zero]; positivity
  · have := d.C.c2 d.t3 ⟨d.C.h3, le_rfl⟩
    have := le_ν (k' := 2) (by rw [hKd]; linarith)
    linarith
  · intro j; exact (d.S.Tend j).trans (le_ν (by rw [hKd]; linarith))
  · intro j hj
    have q := G4 j hj
    have := le_ν (k' := K4) (by rw [hKd]; linarith)
    exact ⟨q.1.trans this, q.2.trans this⟩
  · intro j hj
    have q1 := abs_le.1 (M5 j hj).1
    have q2 := abs_le.1 (M5 j hj).2
    have Fb := g.F_le d.L d.x hL.le d.x0 j
    have bL := mul_le_mul_of_nonneg_right (g.b_le j) hL.le
    have rd : ∀ i, n.w j i ≠ 0 → n.lev i = 7 := fun i hi => by have := g.reads j i hi; omega
    have q3 := g.sum_w_le j (fun i => d.X (.s i) d.t3) (by positivity : 0 ≤ K4 * d.ν)
      fun i hi => (G4 i (by rw [rd i hi]; norm_num)).1
    have q4 : n.wS * (K4 * d.ν) ≤ n.wS * (K4 * d.e) := by gcongr
    have q5 := q2.2
    unfold E at q5
    constructor <;> linarith
  · rw [← hW]; exact len.trans (le_e (by rw [hKd]; linarith))
  · intro j hj; exact (M5 j hj).1.trans (le_e (by rw [hKd]; linarith))
  all_goals
    have cl : c + X0 - A - n.η * d.L - k * d.e ≤ d.X .c d.t3 := by linarith [e3.1]
    have cu : d.X .c d.t3 ≤ max (c + X0 - A - n.η * d.L + k * d.e) (k * d.ν) := by
      refine (d.h.refl .c).val_le d.ha at3 ?_ fun u hu hz => ?_
      · refine le_trans ?_ (le_max_left _ _)
        have := (d.h.refl .c).eq _ _ d.ha at3
        beta_reduce at this ⊢
        linarith [e3.2]
      · have e5 := (d.h.refl .c).eq _ _ (d.ha.trans hu.1) hu.2
        have e6 := abs_le.1 (d.ec' g hu.1 hu.2 le_rfl)
        beta_reduce at e5 ⊢
        rcases le_total u (d.σ 3) with h | h
        · refine le_trans ?_ (le_max_left _ _)
          have q1 := P1 u ⟨hu.1, h.trans σ321⟩
          have q2 := abs_le.1 (R1 u hu.1 (h.trans (σ321.trans σ2123)))
          have q3 := η1 (by linarith [q2.2] : d.L - 31 * (n.K2 * d.e) ≤ sg d.Y 23 d.t3 - sg d.Y 23 u)
          linarith [e6.2]
        · refine le_trans ?_ (le_max_right _ _)
          have q1 := P4 u ⟨h, hu.2⟩
          have q3 := η1 (d.sg_mono g (by norm_num : 23 < 24) ((d.σ_ge (by norm_num)).trans h) hu.2 le_rfl)
          linarith [e6.2]
    have kK : k ≤ K := by rw [hKd]; linarith
    have kKe := le_e kK
    have kKν := le_ν kK
    have kνe : k * d.ν ≤ k * d.e := by gcongr
  · rw [abs_le]
    have m0 := le_max_left 0 (c + X0 - A - n.η * d.L)
    have m1 := le_max_right 0 (c + X0 - A - n.η * d.L)
    constructor
    · have : max 0 (c + X0 - A - n.η * d.L) ≤ d.X .c d.t3 + k * d.e := max_le (by linarith) (by linarith)
      linarith
    · have : max (c + X0 - A - n.η * d.L + k * d.e) (k * d.ν) ≤ max 0 (c + X0 - A - n.η * d.L) + k * d.e :=
        max_le (by linarith) (by linarith)
      linarith
  · intro hneg
    have : 0 ≤ k * d.ν := by positivity
    have := max_le (by linarith : c + X0 - A - n.η * d.L + k * d.e ≤ k * d.ν) le_rfl
    linarith
  · intro u hu
    have q1 := d.C.big u hu
    rw [← this] at q1
    have B0 := g.B0
    have q2 : d.L / K ≤ d.L / (8 * n.B) := by
      apply div_le_div_of_nonneg_left hL.le (by positivity)
      rw [hKd]; linarith
    have q3 : n.K1 * d.e ≤ d.L / (8 * n.B) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_e (k' := 8 * n.B * n.K1) (by rw [hKd]; linarith)).trans small
      linarith
    have q4 : d.L / (4 * n.B) = 2 * (d.L / (8 * n.B)) := by ring
    linarith

end TB
end Orthant
