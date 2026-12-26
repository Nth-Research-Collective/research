import Orthant.Levels

/-! # The gates in one turn: inductions over the levels (Section 3) -/

namespace Orthant
open Set Finset
namespace TB
open Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} (d : TB n) (g : n.Good) {j : ι} {r t : ℝ}

include g
/-- Own signals outside the own intervals cost at most `K3 ν`. -/
theorem own_off (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3)
    (hu : d.Out (upI (n.lev j)) r t) (hr : d.Out (rsI (n.lev j)) r t)
    (ho : ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t) :
    d.Y (.z j) t - d.Y (.z j) r ≤ 3 * n.K3 * d.ν ∧
    d.X (.s j) t - d.X (.s j) r ≤ 5 * n.K3 * d.ν ∧
    (d.Out (dnI (n.lev j)) r t → |E n d.X j t - E n d.X j r| ≤ 4 * n.K3 * d.ν) := by
  have e1 := d.R1 g h1 h2 h3 ho
  have hl := g.lam0; have hb := g.b0 j
  have m1 := mul_le_mul_of_nonneg_left (abs_le.1 (d.S.off _ (rsI_lt (g.lev_lt j)) r t h1 h2 h3 hr)).2 hl.le
  have m2 := mul_le_mul_of_nonneg_left (abs_le.1 (d.S.off _ (upI_lt (g.lev_lt j)) r t h1 h2 h3 hu)).2 hb
  have hKν : 0 ≤ n.K2 * d.ν := mul_nonneg (by linarith [g.K2_pos]) d.hν
  have bK := mul_le_mul_of_nonneg_right (g.b_le j) hKν
  have hν := d.hν; have hw := g.wS0; have hD := g.D0; have hK2 := g.K2_pos; have hbS := g.bS0
  have p1 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
  have p2 : 0 ≤ n.wS * ((2 + n.D * n.K2) * d.ν) := by positivity
  have p3 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
  have p4 : 0 ≤ n.bS * (n.K2 * d.ν) := by positivity
  have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + n.wS * ((2 + n.D * n.K2) * d.ν)
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
  have hy : d.Y (.z j) t - d.Y (.z j) r ≤ 3 * n.K3 * d.ν := by linarith
  refine ⟨hy, by linarith [d.s_up g h1 h2 h3 hr], fun hd => ?_⟩
  have e4 := d.E_ge g h1 h2 h3 hu hr
  have e5 := d.h.mono (.z j) r t (d.t20.trans h1) h2
  rw [abs_le]; constructor <;> linarith [e4.1, e4.2 hd]

/-- Terms with `λ` are covered by `K3`. -/
theorem _root_.Orthant.Net.Good.K3_lam (d : TB n) :
    3 * (n.lam * (n.K2 * d.ν)) ≤ n.K3 * d.ν ∧ 26 * (n.lam * (n.K2 * d.e)) ≤ 9 * (n.K3 * d.e) := by
  have hw := g.wS0; have hD := g.D0; have hK2 := g.K2_pos; have hbS := g.bS0; have hl := g.lam0
  have key : ∀ y, 0 ≤ y → 3 * (n.lam * (n.K2 * y)) ≤ n.K3 * y := fun y hy => by
    have p1 : 0 ≤ n.D * (n.K2 * y) := by positivity
    have p2 : 0 ≤ n.wS * ((2 + n.D * n.K2) * y) := by positivity
    have p4 : 0 ≤ n.bS * (n.K2 * y) := by positivity
    have : n.K3 * y = 2 * y + n.D * (n.K2 * y) + n.wS * ((2 + n.D * n.K2) * y)
      + 3 * (n.lam * (n.K2 * y)) + 6 * (n.bS * (n.K2 * y)) := by unfold Net.K3; ring
    linarith
  have p3 : 0 ≤ n.lam * (n.K2 * d.e) := by have := d.e0; positivity
  exact ⟨key _ d.hν, by linarith [key _ d.e0]⟩

omit g in
theorem intervals (hj : n.lev j < 8) :
    (upI (n.lev j) + 1 ≤ rsI (n.lev j) ∨ rsI (n.lev j) + 1 ≤ upI (n.lev j)) ∧
    (dnI (n.lev j) + 1 ≤ rsI (n.lev j) ∨ rsI (n.lev j) + 1 ≤ dnI (n.lev j)) ∧
    dnI (n.lev j) = upI (n.lev j) + 1 ∧ upI (n.lev j) < 23 ∧ rsI (n.lev j) < 24 := by
  unfold upI rsI dnI; split_ifs <;> omega

/-- Input of the sensor during the own reset. -/
theorem rs_sens {κ : ℝ} (hκ : 0 ≤ κ) (h1 : d.σ (rsI (n.lev j)) ≤ r) (h2 : r ≤ t)
    (h3 : t ≤ d.σ (rsI (n.lev j) + 1)) (hs : ∀ i, n.w j i ≠ 0 → d.X (.s i) t ≤ κ) :
    d.X (.z j) t - d.X (.z j) r - (d.Y (.z j) t - d.Y (.z j) r) ≤
      n.wS * κ - n.lam * (sg d.Y (rsI (n.lev j)) t - sg d.Y (rsI (n.lev j)) r) + n.K3 * d.ν := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := intervals (j := j) (g.lev_lt j)
  have h1' := (d.σ_ge (by omega : rsI (n.lev j) ≤ 25)).trans h1
  have h3' := h3.trans (d.σ_le (by omega))
  have h0 := d.t20.trans h1'
  have hb := g.b0 j; have hl := g.lam0
  have ou : d.Out (upI (n.lev j)) r t := i1.elim
    (fun h => Or.inr ((d.σ_mono h (by omega)).trans h1)) fun h => Or.inl (h3.trans (d.σ_mono h (by omega)))
  have od : d.Out (dnI (n.lev j)) r t := i2.elim
    (fun h => Or.inr ((d.σ_mono h (by omega)).trans h1)) fun h => Or.inl (h3.trans (d.σ_mono h (by omega)))
  have m1 := mul_le_mul_of_nonneg_left (abs_le.1 (d.S.off _ (by omega) r t h1' h2 h3' ou)).1 hb
  have m2 := mul_le_mul_of_nonneg_left (abs_le.1 (d.S.off _ (by omega) r t h1' h2 h3' od)).2 hb
  have hKν : 0 ≤ n.K2 * d.ν := mul_nonneg (by linarith [g.K2_pos]) d.hν
  have bK := mul_le_mul_of_nonneg_right (g.b_le j) hKν
  have hν := d.hν; have hw := g.wS0; have hD := g.D0; have hK2 := g.K2_pos; have hbS := g.bS0
  have p1 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
  have p2 : 0 ≤ n.wS * (n.D * (n.K2 * d.ν)) := by positivity
  have p3 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
  have p4 : 0 ≤ n.bS * (n.K2 * d.ν) := by positivity
  have p5 : 0 ≤ n.wS * d.ν := by positivity
  have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + 2 * (n.wS * d.ν) + n.wS * (n.D * (n.K2 * d.ν))
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
  have Nb := fun i => abs_le.1 (d.hN' (d.at2.trans h1') h3' i r t le_rfl h2 le_rfl)
  have e1 := d.h.ez j h0 h2
  have e2 := g.sum_w_le (κ := κ + d.ν) j
    (fun i => (d.X (.s i) t - d.X (.s i) r) - (d.N (.s i) t - d.N (.s i) r)) (by linarith) fun i hi => by
      linarith [hs i hi, d.h.nonneg (.s i) r h0, (Nb (.s i)).1]
  beta_reduce at e2
  linarith [(Nb (.z j)).2]

/-- Memory after its reset. -/
theorem L2 : ∃ K, 0 ≤ K ∧ ∀ d : TB n, Cl d → K * d.e ≤ d.L → ∀ j, n.lev j = 0 → ∀ t, d.σ 3 ≤ t →
    t ≤ d.σ 21 → d.X (.s j) t ≤ K * d.ν ∧ |E n d.X j t| ≤ K * d.e := by
  have hw := g.wS0; have hK := K30 g; have hl := g.lam0; have hK2 := g.K2_pos; have hQ := g.Q2
  have hDl : n.Q + 2 ≤ n.D - n.lam := by linarith [g.D_ge']
  obtain ⟨k1, hk1⟩ : ∃ k, k = 10 * (1 + n.wS) * n.K3 := ⟨_, rfl⟩
  have k10 : 0 ≤ k1 := by rw [hk1]; positivity
  obtain ⟨k2, hk2⟩ : ∃ k, k = k1 + (30 * n.wS + 20) * n.K3 := ⟨_, rfl⟩
  have k20 : 0 ≤ k2 := by rw [hk2]; positivity
  have hDl0 : 0 ≤ (n.D - n.lam) * n.K2 := mul_nonneg (by linarith) (by linarith)
  refine ⟨12 * n.K3 + 26 * ((n.D - n.lam) * n.K2) + 2 * k2, by positivity, fun d hc small j hj t h1 h2 => ?_⟩
  have he := d.e0; have hν := d.hν; have hνe := d.νe
  have e1 : upI (n.lev j) = 21 := by simp [hj, upI]
  have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
  have e3 : dnI (n.lev j) = 22 := by simp [hj, dnI]
  have rd : ∀ i, n.w j i ≠ 0 → n.lev i = 7 := fun i hi => by have := g.reads j i hi; omega
  have rs7 : ∀ i, n.w j i ≠ 0 → rsI (n.lev i) = 23 := fun i hi => by simp [rd i hi, rsI]
  have up7 : ∀ i, n.w j i ≠ 0 → upI (n.lev i) = 13 := fun i hi => by simp [rd i hi, upI]
  have out7 : ∀ r t, t ≤ d.σ 21 → ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t := fun r t h i hi => by
    rw [rs7 i hi]; exact Or.inl (h.trans (d.σ_mono (by norm_num) (by norm_num)))
  have s23 := d.σ_mono (by norm_num : 2 ≤ 3) (by norm_num)
  have s321 := d.σ_mono (by norm_num : 3 ≤ 21) (by norm_num)
  have at2 := d.at2.trans (d.σ_ge (by norm_num : 2 ≤ 25))
  have M := d.L1mem g hc hj at2 le_rfl
  have M1 := abs_le.1 M.1
  have xQ := (hc.mem j hj).1
  change d.x j ≤ _ at xQ
  rw [← hk1] at M M1
  have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
  have K3e0 : 0 ≤ n.K3 * d.e := by positivity
  have K3ν0 : 0 ≤ n.K3 * d.ν := by positivity
  have k1e : 0 ≤ k1 * d.e := by positivity
  have wKe : 0 ≤ n.wS * (n.K3 * d.e) := by positivity
  have Dle : 0 ≤ (n.D - n.lam) * n.K2 * d.e := by positivity
  have k2e : k2 * d.e = k1 * d.e + 30 * (n.wS * (n.K3 * d.e)) + 20 * (n.K3 * d.e) := by rw [hk2]; ring
  -- the store is emptied
  have DL := mul_le_mul_of_nonneg_right hDl d.hL.le
  obtain ⟨u, hu, hz⟩ := d.rs_empty g (j := j) (by rw [e2]; exact out7 _ _ s321) (by rw [e2]; linarith)
  have S3 : d.X (.s j) (d.σ 3) ≤ 7 * n.K3 * d.ν := by
    have := d.rs_zero g (j := j) (t := d.σ (rsI (n.lev j) + 1)) hu.1 hu.2 le_rfl
      (out7 _ _ (by rw [e2]; exact s321)) hz
    rwa [e2] at this
  -- the sensor is small
  have si : ∀ i, n.w j i ≠ 0 → ∀ t, d.a ≤ t → t ≤ d.σ 13 → d.X (.s i) t ≤ 15 * n.K3 * d.e := fun i hi t a1 a2 =>
    (d.L1gate g hc (by rw [rd i hi]; norm_num) a1 (by rw [up7 i hi]; exact a2)).1
  have s313 := d.σ_mono (by norm_num : 3 ≤ 13) (by norm_num)
  have rk := g.K3_lam d
  have Z3 : d.X (.z j) (d.σ 3) ≤ k2 * d.e := by
    have h0 := d.t20.trans (d.σ_ge (by norm_num : 2 ≤ 25))
    have in3 : ∀ u, d.σ 2 ≤ u → u ≤ d.σ 3 → _ := fun u a1 a2 =>
      d.rs_sens g (j := j) (r := u) (t := d.σ 3) (κ := 15 * n.K3 * d.e) (by positivity) (by rw [e2]; exact a1) a2
        (by rw [e2]) fun i hi => si i hi _ (at2.trans s23) s313
    refine (d.h.refl (.z j)).val_le h0 s23 ?_ fun u hu _ => ?_
    · have q1 := in3 _ le_rfl s23
      have q2 := (d.h.refl (.z j)).eq _ _ h0 s23
      have q3 := mul_le_mul_of_nonneg_left (abs_le.1 (d.sg_total g (by norm_num : 2 < 24))).1 hl.le
      have q4 : d.X (.z j) (d.σ 2) ≤ n.Q * d.L + k1 * d.e + n.wS * (15 * n.K3 * d.e) := by
        have := g.sum_w_le j (fun i => d.X (.s i) (d.σ 2)) (by positivity : 0 ≤ 15 * n.K3 * d.e)
          fun i hi => si i hi _ at2 (d.σ_mono (by norm_num) (by norm_num))
        have h' := M.2.2
        unfold E at h'; linarith
      have q5 := mul_le_mul_of_nonneg_right (by linarith [g.lam2, g.bS0] : n.Q ≤ n.lam) d.hL.le
      have : d.e = d.τ + d.ν := rfl
      rw [← this] at q3
      rw [e2] at q1
      linarith
    · have q1 := in3 u hu.1 hu.2
      have q2 := (d.h.refl (.z j)).eq _ _ (h0.trans hu.1) hu.2
      have q3 := mul_le_mul_of_nonneg_left (d.sg_mono g (by norm_num : 2 < 24)
        ((d.σ_ge (by norm_num)).trans hu.1) hu.2 (d.σ_le (by norm_num))) hl.le
      rw [e2] at q1
      linarith
  have E3 : |E n d.X j (d.σ 3)| ≤ k2 * d.e := by
    have h0 := d.t20.trans (d.σ_ge (by norm_num : 3 ≤ 25))
    have q1 := g.sum_w_le j (fun i => d.X (.s i) (d.σ 3)) (by positivity : 0 ≤ 15 * n.K3 * d.e)
      fun i hi => si i hi _ (at2.trans s23) s313
    have q2 : 0 ≤ ∑ i, n.w j i * d.X (.s i) (d.σ 3) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (d.h.nonneg _ _ h0)
    have q3 := d.h.nonneg (.z j) _ h0
    unfold E; rw [abs_le]; constructor <;> linarith
  have T := d.own_off g (j := j) (d.σ_ge (by norm_num)) h1 (h2.trans (d.σ_le (by norm_num)))
    (Or.inl (by rw [e1]; exact h2)) (Or.inr (by rw [e2])) (out7 _ _ h2)
  have T3 := abs_le.1 (T.2.2 (Or.inl (by rw [e3]; exact h2.trans (d.σ_mono (by norm_num) (by norm_num)))))
  have E3' := abs_le.1 E3
  have p1 : 0 ≤ (n.D - n.lam) * n.K2 * d.ν := by positivity
  have p2 : 0 ≤ k2 * d.ν := by positivity
  have p3 : 0 ≤ k2 * d.e := by positivity
  refine ⟨by linarith [T.2.1], ?_⟩
  rw [abs_le]; constructor <;> linarith

omit g in
/-- Order of the write and reset intervals of two levels. -/
theorem order {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) (hp : p < 8) :
    upI q + 2 ≤ upI p ∧ upI p + 2 ≤ rsI q ∧ rsI q + 1 ≤ rsI p := by
  unfold upI rsI; split_ifs <;> omega

/-- Values of the gates between write and reset. -/
theorem L3 (p : ℕ) (hp : p < 8) : ∃ K, 0 ≤ K ∧ ∀ d : TB n, Cl d → K * d.e ≤ d.L → ∀ j, n.lev j ≠ 0 →
    n.lev j ≤ p → ∀ t, d.σ (upI (n.lev j) + 2) ≤ t → t ≤ d.σ (rsI (n.lev j)) →
    |d.X (.s j) t - n.val d.L d.x j| ≤ K * d.e ∧ |E n d.X j t - n.val d.L d.x j| ≤ K * d.e := by
  induction p with
  | zero => exact ⟨0, le_rfl, fun d _ _ j h1 h2 => absurd (Nat.le_zero.1 h2) h1⟩
  | succ p ih =>
    obtain ⟨K, hK0, hK⟩ := ih (by omega)
    have hw := g.wS0; have hK3 := K30 g; have hK2 := g.K2_pos; have hbS := g.bS0
    have hKW : 0 ≤ n.KW := by unfold Net.KW; positivity
    obtain ⟨k0, hk0⟩ : ∃ k, k = K + 15 * n.K3 + 10 * (1 + n.wS) * n.K3 := ⟨_, rfl⟩
    have k00 : 0 ≤ k0 := by rw [hk0]; positivity
    refine ⟨K + 2 * (n.KW * (k0 + 1)) + 3 * n.K3, by positivity, fun d hc small j hj hjp t h1 h2 => ?_⟩
    have he := d.e0
    have p1 : 0 ≤ n.KW * (k0 + 1) * d.e := by positivity
    have p2 : 0 ≤ n.K3 * d.e := by positivity
    have p3 : 0 ≤ K * d.e := by positivity
    have p4 : 0 ≤ (1 + n.wS) * n.K3 * d.e := by positivity
    have k0e : k0 * d.e = K * d.e + 15 * (n.K3 * d.e) + 10 * ((1 + n.wS) * n.K3 * d.e) := by rw [hk0]; ring
    have IH := hK d hc (by linarith)
    rcases Nat.lt_or_ge p (n.lev j) with hlt | hle
    swap
    · have q := IH j hj hle t h1 h2
      exact ⟨q.1.trans (by linarith), q.2.trans (by linarith)⟩
    have hjp : n.lev j = p + 1 := by omega
    obtain ⟨i1, i2, i3, i4, i5⟩ := intervals (j := j) (g.lev_lt j)
    have hur : upI (n.lev j) + 2 ≤ rsI (n.lev j) := by
      rcases up_ne_rs g j with h' | h'
      · exact h'.2.2
      · exact absurd h'.1 hj
    have aU := d.at2.trans (d.σ_ge (by omega : upI (n.lev j) ≤ 25))
    have W := d.L1gate g hc hj aU le_rfl
    have rd : ∀ i, n.w j i ≠ 0 → (n.lev i = 0 ∧ n.lev j = 1) ∨ (1 ≤ n.lev i ∧ n.lev i < n.lev j) := fun i hi => by
      have := g.reads j i hi; omega
    have R := d.write g (j := j) (ε := k0 * d.e) (by positivity) (n.val d.L d.x)
      (W.1.trans (by linarith)) (W.2.trans (by linarith)) (fun i hi t ht => by
        rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [Net.val_mem _ _ i r1]
          have ht2 := ht.2
          rw [r2] at ht2
          exact (d.L1mem g hc r1 (aU.trans ht.1) ht2).1.trans (by linarith)
        · obtain ⟨o1, o2, o3⟩ := order r1 r2 (g.lev_lt j)
          exact (IH i (by omega) (by omega) t ((d.σ_mono o1 (by omega)).trans ht.1)
            (ht.2.trans (d.σ_mono o2 (rsI_lt (g.lev_lt i)).le.step))).1.trans (by linarith))
      (fun i hi => Or.inl (by
        rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [r1, r2]; exact d.σ_mono (by decide) (by decide)
        · exact d.σ_mono (order r1 r2 (g.lev_lt j)).2.1 (rsI_lt (g.lev_lt i)).le.step))
    rw [← g.val_gate d.L d.x j hj] at R
    have v0 := g.val_nonneg d.L d.x d.x0 j
    have R1 := abs_le.1 R.1
    have R2 := abs_le.1 R.2
    have KWk : n.KW * (k0 * d.e + d.e) = n.KW * (k0 + 1) * d.e := by ring
    rw [KWk] at R1 R2
    have H := d.hold g (j := j) p1 (d.σ_ge (by omega)) h1 (h2.trans (d.σ_le (by omega)))
      (Or.inr (d.σ_mono (by omega) (by omega))) (Or.inl h2) (by linarith)
    have H4 := H.2.2.2 (Or.inr (by rw [i3]))
    have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
    rw [abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [H.1, H.2.1, H.2.2.1]

/-- Gates of positive level after their reset. The bound does not contain `τ`. -/
theorem L4 (p : ℕ) (hp : p < 8) : ∃ K, 0 ≤ K ∧ ∀ d : TB n, Cl d → K * d.e ≤ d.L → ∀ j, n.lev j ≠ 0 →
    n.lev j ≤ p → ∀ t, d.σ (rsI (n.lev j) + 1) ≤ t → t ≤ d.t3 →
    d.X (.s j) t ≤ K * d.ν ∧ |E n d.X j t| ≤ K * d.ν := by
  induction p with
  | zero => exact ⟨0, le_rfl, fun d _ _ j h1 h2 => absurd (Nat.le_zero.1 h2) h1⟩
  | succ p ih =>
    obtain ⟨K, hK0, hK⟩ := ih (by omega)
    obtain ⟨Kv, hKv0, hKv⟩ := L3 g 7 (by norm_num)
    obtain ⟨Km, hKm0, hKm⟩ := L2 g
    have hw := g.wS0; have hK3 := K30 g; have hK2 := g.K2_pos; have hbS := g.bS0; have hl := g.lam0
    have hQ := g.Q2
    have hDl : n.Q + 2 ≤ n.D - n.lam := by linarith [g.D_ge']
    have hDl0 : 0 ≤ (n.D - n.lam) * n.K2 := mul_nonneg (by linarith) (by linarith)
    have wK : 0 ≤ n.wS * (K + Km) := by positivity
    refine ⟨K + 2 * Kv + 2 * Km + 26 * ((n.D - n.lam) * n.K2) + 2 * (n.wS * (K + Km)) + 20 * n.K3,
      by positivity, fun d hc small j hj hjp t h1 h2 => ?_⟩
    have he := d.e0; have hν := d.hν
    have a1 : 0 ≤ K * d.e := by positivity
    have a2 : 0 ≤ Kv * d.e := by positivity
    have a3 : 0 ≤ Km * d.e := by positivity
    have a4 : 0 ≤ (n.D - n.lam) * n.K2 * d.e := by positivity
    have a5 : 0 ≤ n.wS * (K + Km) * d.e := by positivity
    have a6 : 0 ≤ n.K3 * d.e := by positivity
    have b1 : 0 ≤ K * d.ν := by positivity
    have b2 : 0 ≤ Kv * d.ν := by positivity
    have b3 : 0 ≤ Km * d.ν := by positivity
    have b4 : 0 ≤ (n.D - n.lam) * n.K2 * d.ν := by positivity
    have b5 : 0 ≤ n.wS * (K + Km) * d.ν := by positivity
    have b6 : 0 ≤ n.K3 * d.ν := by positivity
    have IH := hK d hc (by linarith)
    rcases Nat.lt_or_ge p (n.lev j) with hlt | hle
    swap
    · have q := IH j hj hle t h1 h2
      exact ⟨q.1.trans (by linarith), q.2.trans (by linarith)⟩
    have hjp : n.lev j = p + 1 := by omega
    obtain ⟨i1, i2, i3, i4, i5⟩ := intervals (j := j) (g.lev_lt j)
    have hur : upI (n.lev j) + 2 ≤ rsI (n.lev j) := by
      rcases up_ne_rs g j with h' | h'
      · exact h'.2.2
      · exact absurd h'.1 hj
    have rd : ∀ i, n.w j i ≠ 0 → (n.lev i = 0 ∧ n.lev j = 1) ∨ (1 ≤ n.lev i ∧ n.lev i < n.lev j) := fun i hi => by
      have := g.reads j i hi; omega
    -- all read stores are small from the start of the reset on
    have oR : ∀ i, n.w j i ≠ 0 → rsI (n.lev i) + 1 ≤ rsI (n.lev j) := fun i hi => by
      rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r1, r2]; decide
      · exact (order r1 r2 (g.lev_lt j)).2.2
    have out : ∀ r t, d.σ (rsI (n.lev j)) ≤ r → ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t := fun r t h i hi =>
      Or.inr ((d.σ_mono (oR i hi) (by omega)).trans h)
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = (K + Km) * d.ν := ⟨_, rfl⟩
    have κ0 : 0 ≤ κ := by rw [hκ]; positivity
    have si : ∀ i, n.w j i ≠ 0 → ∀ u, d.σ (rsI (n.lev j)) ≤ u → u ≤ d.σ (rsI (n.lev j) + 1) →
        d.X (.s i) u ≤ κ := fun i hi u u1 u2 => by
      rw [hκ]
      rcases rd i hi with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r2] at u1 u2
        exact (hKm d hc (by linarith) i r1 u ((d.σ_mono (by decide) (by decide)).trans u1)
          (u2.trans (d.σ_mono (by decide) (by decide)))).1.trans (by linarith)
      · exact (IH i (by omega) (by omega) u ((d.σ_mono (oR i hi) (by omega)).trans u1)
          (u2.trans (d.σ_le (by omega)))).1.trans (by linarith)
    have hle := d.S.le (rsI (n.lev j)) (by omega)
    have g2 := d.σ_ge (by omega : rsI (n.lev j) ≤ 25)
    have h0 := d.t20.trans g2
    have V := hKv d hc (by linarith) j hj (by have := g.lev_lt j; omega) _
      (d.σ_mono hur (by omega)) le_rfl
    have V1 := abs_le.1 V.1
    have V2 := abs_le.1 V.2
    have vb := g.val_le d.L d.x d.hL.le d.x0 j hj
    have bL := mul_le_mul_of_nonneg_right (g.b_le j) d.hL.le
    have Lpos := d.hL
    have QbL : 2 * d.L + n.bS * d.L ≤ n.Q * d.L := by
      have := mul_nonneg hbS d.hL.le
      have e : n.Q * d.L = 2 * d.L + 2 * (n.bS * d.L) := by unfold Net.Q; ring
      linarith
    have DL := mul_le_mul_of_nonneg_right hDl d.hL.le
    have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
    obtain ⟨u, hu, hz⟩ := d.rs_empty g (j := j) (out _ _ le_rfl) (by linarith)
    have S3 := d.rs_zero g (j := j) hu.1 hu.2 le_rfl (out _ _ hu.1) hz
    have rk := g.K3_lam d
    have κe : n.wS * κ = n.wS * (K + Km) * d.ν := by rw [hκ]; ring
    have κe' : n.wS * (K + Km) * d.ν ≤ n.wS * (K + Km) * d.e := d.νeK wK
    have Z3 : d.X (.z j) (d.σ (rsI (n.lev j) + 1)) ≤ n.wS * κ + 2 * n.K3 * d.ν := by
      have in3 : ∀ u, d.σ (rsI (n.lev j)) ≤ u → u ≤ d.σ (rsI (n.lev j) + 1) → _ := fun u a1 a2 =>
        d.rs_sens g (j := j) (r := u) κ0 a1 a2 le_rfl fun i hi => si i hi _ hle le_rfl
      refine (d.h.refl (.z j)).val_le h0 hle ?_ fun u hu _ => ?_
      · have q1 := in3 _ le_rfl hle
        have q2 := (d.h.refl (.z j)).eq _ _ h0 hle
        have q3 := mul_le_mul_of_nonneg_left (abs_le.1 (d.sg_total g i5)).1 hl.le
        have q4 := g.sum_w_le j (fun i => d.X (.s i) (d.σ (rsI (n.lev j)))) κ0 fun i hi => si i hi _ le_rfl hle
        have h' := V2.2
        unfold E at h'
        have q5 := mul_le_mul_of_nonneg_right (by linarith [g.lam2] : n.Q ≤ n.lam) d.hL.le
        have : d.e = d.τ + d.ν := rfl
        rw [← this] at q3
        beta_reduce at q2 ⊢
        linarith
      · have q1 := in3 u hu.1 hu.2
        have q2 := (d.h.refl (.z j)).eq _ _ (h0.trans hu.1) hu.2
        have q3 := mul_le_mul_of_nonneg_left (d.sg_mono g i5 (g2.trans hu.1) hu.2 (d.σ_le (by omega))) hl.le
        beta_reduce at q2 ⊢
        linarith
    have E3 : |E n d.X j (d.σ (rsI (n.lev j) + 1))| ≤ n.wS * κ + 2 * n.K3 * d.ν := by
      have q1 := g.sum_w_le j (fun i => d.X (.s i) (d.σ (rsI (n.lev j) + 1))) κ0 fun i hi => si i hi _ hle le_rfl
      have q2 : 0 ≤ ∑ i, n.w j i * d.X (.s i) (d.σ (rsI (n.lev j) + 1)) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (d.h.nonneg _ _ (h0.trans hle))
      have q3 := d.h.nonneg (.z j) _ (h0.trans hle)
      unfold E; rw [abs_le]; constructor <;> linarith
    have T := d.own_off g (j := j) (g2.trans hle) h1 h2
      (Or.inr (d.σ_mono (by omega) (by omega))) (Or.inr le_rfl) (out _ _ (hle.trans le_rfl))
    have T3 := abs_le.1 (T.2.2 (Or.inr (d.σ_mono (by omega) (by omega))))
    have E3' := abs_le.1 E3
    refine ⟨by linarith [T.2.1], ?_⟩
    rw [abs_le]; constructor <;> linarith

/-- The new memory. -/
theorem L5 : ∃ K, 0 ≤ K ∧ ∀ d : TB n, Cl d → K * d.e ≤ d.L → ∀ j, n.lev j = 0 → ∀ t, d.σ 23 ≤ t →
    t ≤ d.t3 → |d.X (.s j) t - n.F d.L d.x j| ≤ K * d.e ∧ |E n d.X j t - n.F d.L d.x j| ≤ K * d.e := by
  obtain ⟨Kv, hKv0, hKv⟩ := L3 g 7 (by norm_num)
  obtain ⟨Km, hKm0, hKm⟩ := L2 g
  have hw := g.wS0; have hK3 := K30 g; have hK2 := g.K2_pos; have hbS := g.bS0
  have hKW : 0 ≤ n.KW := by unfold Net.KW; positivity
  refine ⟨Kv + Km + 2 * (n.KW * (Kv + Km + 1)) + 3 * n.K3, by positivity, fun d hc small j hj t h1 h2 => ?_⟩
  have he := d.e0
  have p1 : 0 ≤ n.KW * (Kv + Km + 1) * d.e := by positivity
  have p2 : 0 ≤ n.K3 * d.e := by positivity
  have p3 : 0 ≤ Kv * d.e := by positivity
  have p4 : 0 ≤ Km * d.e := by positivity
  have e1 : upI (n.lev j) = 21 := by simp [hj, upI]
  have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
  have e3 : dnI (n.lev j) = 22 := by simp [hj, dnI]
  have rd : ∀ i, n.w j i ≠ 0 → n.lev i = 7 := fun i hi => by have := g.reads j i hi; omega
  have M := hKm d hc (by linarith) j hj (d.σ 21) (d.σ_mono (by norm_num) (by norm_num)) le_rfl
  have Kmν := d.νeK hKm0
  have R := d.write g (j := j) (ε := (Kv + Km) * d.e) (by positivity) (n.val d.L d.x)
    (by rw [e1]; linarith [M.1]) (by rw [e1]; linarith [M.2]) (fun i hi t ht => by
      rw [e1] at ht
      have hu : upI (n.lev i) = 13 := by simp [rd i hi, upI]
      have hr : rsI (n.lev i) = 23 := by simp [rd i hi, rsI]
      exact (hKv d hc (by linarith) i (by rw [rd i hi]; norm_num) (by rw [rd i hi]) t
        (by rw [hu]; exact (d.σ_mono (by norm_num) (by norm_num)).trans ht.1) (by rw [hr]; exact ht.2)).1.trans
        (by linarith))
    (fun i hi => Or.inl (by
      have hr : rsI (n.lev i) = 23 := by simp [rd i hi, rsI]
      rw [e1, hr]))
  change |_ - n.F d.L d.x j| ≤ _ ∧ |_ - n.F d.L d.x j| ≤ _ at R
  rw [e1] at R
  have KWk : n.KW * ((Kv + Km) * d.e + d.e) = n.KW * (Kv + Km + 1) * d.e := by ring
  rw [KWk] at R
  have R1 := abs_le.1 R.1
  have R2 := abs_le.1 R.2
  have F0 : 0 ≤ n.F d.L d.x j := le_max_left _ _
  have H := d.hold g (j := j) p1 (d.σ_ge (by norm_num)) h1 h2
    (Or.inr (by rw [e1]; exact d.σ_mono (by norm_num) (by norm_num)))
    (Or.inr (by rw [e2]; exact d.σ_mono (by norm_num) (by norm_num))) (by linarith)
  have H4 := H.2.2.2 (Or.inr (by rw [e3]))
  have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [H.1, H.2.1, H.2.2.1]

end TB
end Orthant
