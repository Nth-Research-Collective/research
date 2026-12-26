import Orthant.Steps

/-! # The gates in one turn, level by level (Section 3) -/

namespace Orthant
open Set Finset

/-- Gate values, computed level by level from the memory `x`. -/
noncomputable def Net.gv {ι : Type} [Fintype ι] (n : Net ℝ ι) (L : ℝ) (x : ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun j => if n.lev j = 0 then x j else 0
  | p + 1 => fun j => if n.lev j = 0 then x j else max 0 (n.b j * L - ∑ i, n.w j i * n.gv L x p i)

/-- The value of each gate, equation (3) of the paper. -/
noncomputable def Net.val {ι : Type} [Fintype ι] (n : Net ℝ ι) (L : ℝ) (x : ι → ℝ) : ι → ℝ := n.gv L x 7
/-- The new memory `F_L(x)`. -/
noncomputable def Net.F {ι : Type} [Fintype ι] (n : Net ℝ ι) (L : ℝ) (x : ι → ℝ) (j : ι) : ℝ :=
  max 0 (n.b j * L - ∑ i, n.w j i * n.val L x i)

section val
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} (g : n.Good) (L : ℝ) (x : ι → ℝ)
include g
theorem Net.Good.gv_succ (p : ℕ) : ∀ j, n.lev j ≤ p → n.gv L x (p + 1) j = n.gv L x p j := by
  induction p with
  | zero => intro j hj; simp [Net.gv, Nat.le_zero.1 hj]
  | succ p ih =>
    intro j hj
    by_cases h0 : n.lev j = 0
    · simp [Net.gv, h0]
    · have : ∑ i, n.w j i * n.gv L x (p + 1) i = ∑ i, n.w j i * n.gv L x p i :=
        Finset.sum_congr rfl fun i _ => by
          by_cases hw : n.w j i = 0
          · simp [hw]
          · rw [ih i (by have := g.reads j i hw; omega)]
      have a : n.gv L x (p + 1 + 1) j = max 0 (n.b j * L - ∑ i, n.w j i * n.gv L x (p + 1) i) := if_neg h0
      have b : n.gv L x (p + 1) j = max 0 (n.b j * L - ∑ i, n.w j i * n.gv L x p i) := if_neg h0
      rw [a, b, this]

theorem Net.Good.val_gate (j : ι) (hj : n.lev j ≠ 0) :
    n.val L x j = max 0 (n.b j * L - ∑ i, n.w j i * n.val L x i) := by
  have := g.gv_succ L x 7 j (by have := g.lev_lt j; omega)
  unfold Net.val; rw [← this]; simp only [Net.gv, hj, if_false]
omit g in
theorem Net.val_mem (j : ι) (hj : n.lev j = 0) : n.val L x j = x j := by
  simp [Net.val, Net.gv, hj]
theorem Net.Good.val_nonneg (hx : ∀ j, 0 ≤ x j) (j : ι) : 0 ≤ n.val L x j := by
  by_cases hj : n.lev j = 0
  · rw [Net.val_mem L x j hj]; exact hx j
  · rw [g.val_gate L x j hj]; exact le_max_left _ _
theorem Net.Good.F_le (hL : 0 ≤ L) (hx : ∀ j, 0 ≤ x j) (j : ι) : n.F L x j ≤ n.b j * L := by
  refine max_le (mul_nonneg (g.b0 j) hL) ?_
  have : 0 ≤ ∑ i, n.w j i * n.val L x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (g.val_nonneg L x hx i)
  linarith
theorem Net.Good.val_le (hL : 0 ≤ L) (hx : ∀ j, 0 ≤ x j) (j : ι) (hj : n.lev j ≠ 0) :
    n.val L x j ≤ n.b j * L := by rw [g.val_gate L x j hj]; exact g.F_le L x hL hx j
theorem Net.Good.sum_w_le {κ : ℝ} (j : ι) (f : ι → ℝ) (hκ : 0 ≤ κ) (hf : ∀ i, n.w j i ≠ 0 → f i ≤ κ) :
    ∑ i, n.w j i * f i ≤ n.wS * κ := by
  have h1 : ∑ i, n.w j i * f i ≤ ∑ i, n.w j i * κ := Finset.sum_le_sum fun i _ => by
    by_cases hw : n.w j i = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hf i hw) (g.w0 j i)
  rw [← Finset.sum_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (g.w_le j) hκ)
end val

namespace TB
open Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} (d : TB n) (g : n.Good) {j : ι} {r t : ℝ}

/-- `τ`-clean gates, Definition 3.1. -/
structure Cl (d : TB n) : Prop where
  gate : ∀ j, n.lev j ≠ 0 → d.X (.s j) d.a ≤ d.τ ∧ |E n d.X j d.a| ≤ d.τ
  mem : ∀ j, n.lev j = 0 → d.X (.s j) d.a ≤ n.Q * d.L ∧ d.X (.z j) d.a ≤ n.Q * d.L

/-- The memory at the start. -/
def x (d : TB n) (j : ι) : ℝ := d.X (.s j) d.a
theorem x0 (j : ι) : 0 ≤ d.x j := d.h.nonneg _ _ d.ha

theorem mono_e {K K' : ℝ} (h : K ≤ K') : K * d.e ≤ K' * d.e := mul_le_mul_of_nonneg_right h d.e0
theorem mono_ν {K K' : ℝ} (h : K ≤ K') : K * d.ν ≤ K' * d.ν := mul_le_mul_of_nonneg_right h d.hν
theorem νeK {K : ℝ} (h : 0 ≤ K) : K * d.ν ≤ K * d.e := mul_le_mul_of_nonneg_left d.νe h

include g
theorem K30 : 1 ≤ n.K3 := (ops_facts g).2.2.2

/-- Outside the own write and reset, `s_j` and `E_j` change little if `E_j` is not very negative. -/
theorem hold {ε : ℝ} (hε : 0 ≤ ε) (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3)
    (hu : d.Out (upI (n.lev j)) r t) (hr : d.Out (rsI (n.lev j)) r t) (hE : -ε ≤ E n d.X j r) :
    -(n.K3 * d.ν) ≤ d.X (.s j) t - d.X (.s j) r ∧
    d.X (.s j) t - d.X (.s j) r ≤ ε + 3 * n.K3 * d.ν ∧
    -(n.K3 * d.ν) ≤ E n d.X j t - E n d.X j r ∧
    (d.Out (dnI (n.lev j)) r t → E n d.X j t - E n d.X j r ≤ ε + 2 * n.K3 * d.ν) := by
  have e1 := (d.s_out g h1 h2 h3 hr).1
  have e2 := d.s_up g h1 h2 h3 hr
  have e3 := d.R2 g h1 h2 h3 hu hr
  have e4 := d.E_ge g h1 h2 h3 hu hr
  have e5 := d.h.mono (.z j) r t (d.t20.trans h1) h2
  have e6 : max 0 (-E n d.X j r) ≤ ε := max_le hε (by linarith)
  have e7 := mul_le_mul_of_nonneg_right (ops_facts g).1 d.hν
  exact ⟨by linarith, by linarith, by linarith [e4.1], fun h => by linarith [e4.2 h]⟩

theorem up_ne_rs (j : ι) : upI (n.lev j) + 1 ≤ rsI (n.lev j) ∧ 1 ≤ n.lev j ∧ upI (n.lev j) + 2 ≤ rsI (n.lev j)
    ∨ n.lev j = 0 ∧ upI (n.lev j) = 21 ∧ rsI (n.lev j) = 2 := by
  have := g.lev_lt j; unfold upI rsI
  rcases Nat.eq_zero_or_pos (n.lev j) with h | h
  · right; simp [h]
  · left; split_ifs <;> omega

/-- Memory before its reset. -/
theorem L1mem (hc : Cl d) (hj : n.lev j = 0) (h1 : d.a ≤ t) (h2 : t ≤ d.σ 2) :
    |d.X (.s j) t - d.x j| ≤ 10 * (1 + n.wS) * n.K3 * d.e ∧
    -(10 * (1 + n.wS) * n.K3 * d.e) ≤ E n d.X j t ∧
    E n d.X j t ≤ n.Q * d.L + 10 * (1 + n.wS) * n.K3 * d.e := by
  have hw := g.wS0; have hK := K30 g; have he := d.e0
  have hτe : d.τ ≤ d.e := by unfold e; linarith [d.hν]
  have wK : 0 ≤ n.wS * d.e := by positivity
  have wK3 : n.wS * d.e ≤ n.wS * (n.K3 * d.e) := by
    refine mul_le_mul_of_nonneg_left ?_ hw; nlinarith
  have K3e : d.e ≤ n.K3 * d.e := by nlinarith
  have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
  have s0 : 0 ≤ ∑ i, n.w j i * d.X (.s i) d.a :=
    Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (d.h.nonneg _ _ d.ha)
  have Ea : -(n.wS * d.e) ≤ E n d.X j d.a := by
    have q1 := g.sum_w_le j (fun i => d.X (.s i) d.a) he fun i hi =>
      ((hc.gate i (by have := g.reads j i hi; omega)).1).trans hτe
    have q2 := d.h.nonneg (.z j) d.a d.ha
    unfold E; linarith
  have Ea' : E n d.X j d.a ≤ n.Q * d.L := by
    have := (hc.mem j hj).2; unfold E; linarith
  have hm : max 0 (-E n d.X j d.a) ≤ n.wS * d.e := max_le wK (by linarith)
  have P : ∀ t, d.a ≤ t → t ≤ d.t2 → |d.X (.s j) t - d.x j| ≤ n.wS * d.e + 3 * n.K3 * d.e ∧
      |E n d.X j t - E n d.X j d.a| ≤ n.wS * d.e + 2 * n.K3 * d.e := fun t h1 h2 => by
    have p := d.pre g (j := j) h1 h2
    have p2 := abs_le.1 p.2.1
    have p3 := abs_le.1 p.2.2
    have p4 := d.h.mono (.z j) d.a t d.ha h1
    unfold x; rw [abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [p.1]
  rcases le_total t d.t2 with h | h
  · have p := P t h1 h
    have p1 := abs_le.1 p.1
    have p2 := abs_le.1 p.2
    rw [abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have p := P d.t2 d.at2 le_rfl
    have p1 := abs_le.1 p.1
    have p2 := abs_le.1 p.2
    have e1 : upI (n.lev j) = 21 := by simp [hj, upI]
    have e2 : rsI (n.lev j) = 2 := by simp [hj, rsI]
    have e3 : dnI (n.lev j) = 22 := by simp [hj, dnI]
    have q := d.hold g (j := j) (ε := 2 * n.wS * d.e + 2 * n.K3 * d.e) (by positivity) le_rfl h
      (h2.trans (d.σ_le (by norm_num))) (Or.inl (by rw [e1]; exact h2.trans (d.σ_mono (by norm_num) (by norm_num))))
      (Or.inl (by rw [e2]; exact h2)) (by linarith)
    have q4 := q.2.2.2 (Or.inl (by rw [e3]; exact h2.trans (d.σ_mono (by norm_num) (by norm_num))))
    rw [abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [q.1, q.2.1, q.2.2.1]

/-- A gate of positive level before its write. -/
theorem L1gate (hc : Cl d) (hj : n.lev j ≠ 0) (h1 : d.a ≤ t) (h2 : t ≤ d.σ (upI (n.lev j))) :
    d.X (.s j) t ≤ 15 * n.K3 * d.e ∧ |E n d.X j t| ≤ 15 * n.K3 * d.e := by
  have hK := K30 g; have he := d.e0
  have hτe : d.τ ≤ d.e := by unfold e; linarith [d.hν]
  have K3e : d.e ≤ n.K3 * d.e := by nlinarith
  have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
  have hc' := hc.gate j hj
  have Ea := abs_le.1 hc'.2
  have hm : max 0 (-E n d.X j d.a) ≤ d.e := max_le he (by linarith)
  have P : ∀ t, d.a ≤ t → t ≤ d.t2 → d.X (.s j) t ≤ 5 * n.K3 * d.e ∧
      |E n d.X j t| ≤ 4 * n.K3 * d.e := fun t h1 h2 => by
    have p := d.pre g (j := j) h1 h2
    have p2 := abs_le.1 p.2.1
    have p3 := abs_le.1 p.2.2
    have p4 := d.h.mono (.z j) d.a t d.ha h1
    rw [abs_le]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [p.1]
  rcases le_total t d.t2 with h | h
  · have p := P t h1 h
    have p2 := abs_le.1 p.2
    rw [abs_le]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have p := P d.t2 d.at2 le_rfl
    have p2 := abs_le.1 p.2
    have hu : upI (n.lev j) < 24 := upI_lt (g.lev_lt j)
    have hud : dnI (n.lev j) = upI (n.lev j) + 1 := by unfold dnI upI; split_ifs <;> omega
    have hur : upI (n.lev j) + 1 ≤ rsI (n.lev j) := by
      rcases up_ne_rs g j with h' | h'
      · exact h'.1
      · exact absurd h'.1 hj
    have hr := rsI_lt (g.lev_lt j)
    have q := d.hold g (j := j) (ε := 4 * n.K3 * d.e) (by positivity) le_rfl h
      (h2.trans (d.σ_le (by omega))) (Or.inl h2)
      (Or.inl (h2.trans (d.σ_mono (by omega) (by omega)))) (by linarith)
    have q4 := q.2.2.2 (Or.inl (h2.trans (d.σ_mono (by omega) (by omega))))
    rw [abs_le]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [q.1, q.2.1, q.2.2.1]

/-- The constant of one write step. -/
noncomputable def _root_.Orthant.Net.KW (n : Net ℝ ι) : ℝ := 200 * (1 + n.wS) * (1 + n.bS) * n.K3 * n.K2

set_option maxHeartbeats 1600000 in
/-- One write: if the read stores are near `γ`, the store and `E_j` get near `[b_j L - ∑ w γ]^+`. -/
theorem write {ε : ℝ} (hε : 0 ≤ ε) (γ : ι → ℝ)
    (hs : d.X (.s j) (d.σ (upI (n.lev j))) ≤ ε) (hE : |E n d.X j (d.σ (upI (n.lev j)))| ≤ ε)
    (hγ : ∀ i, n.w j i ≠ 0 → ∀ t ∈ Icc (d.σ (upI (n.lev j))) (d.σ (upI (n.lev j) + 2)),
      |d.X (.s i) t - γ i| ≤ ε)
    (ho : ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) (d.σ (upI (n.lev j))) (d.σ (upI (n.lev j) + 2))) :
    |d.X (.s j) (d.σ (upI (n.lev j) + 2)) - max 0 (n.b j * d.L - ∑ i, n.w j i * γ i)| ≤
      n.KW * (ε + d.e) ∧
    |E n d.X j (d.σ (upI (n.lev j) + 2)) - max 0 (n.b j * d.L - ∑ i, n.w j i * γ i)| ≤
      n.KW * (ε + d.e) := by
  have hw := g.wS0; have hK := K30 g; have he := d.e0; have hK2 := g.K2_pos
  have hb := g.b0 j; have hbS := g.b_le j; have hbS0 := g.bS0
  have hl := g.lam0; have hD := g.D0; have hν := d.hν; have hνe := d.νe
  have ku : upI (n.lev j) < 23 := by have := g.lev_lt j; unfold upI; split_ifs <;> omega
  have hud : dnI (n.lev j) = upI (n.lev j) + 1 := by unfold dnI upI; split_ifs <;> omega
  have kr := rsI_lt (g.lev_lt j)
  have hrs : ∀ r t, d.σ (upI (n.lev j)) ≤ r → t ≤ d.σ (upI (n.lev j) + 2) → d.Out (rsI (n.lev j)) r t := by
    intro r t h1 h2
    rcases up_ne_rs g j with h' | h'
    · exact Or.inl (h2.trans (d.σ_mono h'.2.2 (by omega)))
    · exact Or.inr ((d.σ_mono (by omega) (by omega)).trans h1)
  have UL := d.up_le g (j := j) (t := d.σ (upI (n.lev j) + 1)) (d.S.le _ (by omega)) le_rfl
    fun i hi => (ho i hi).sub le_rfl (d.S.le _ (by omega))
  generalize hU : upI (n.lev j) = U at *
  have le1 := d.S.le U (by omega)
  have le2 := d.S.le (U + 1) (by omega)
  have a0 := d.σ_ge (by omega : U ≤ 25)
  have a2 := d.σ_le (by omega : U + 2 ≤ 25)
  have a00 := d.t20.trans a0
  set r := d.σ U with hr
  set m := d.σ (U + 1) with hm
  set t := d.σ (U + 2) with ht
  obtain ⟨G, hG⟩ : ∃ G, G = max 0 (n.b j * d.L - ∑ i, n.w j i * γ i) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact le_max_left _ _
  have G1 : n.b j * d.L - ∑ i, n.w j i * γ i ≤ G := by rw [hG]; exact le_max_right _ _
  -- monomials
  have K3ν := d.νeK (by linarith : 0 ≤ n.K3)
  have wε : 0 ≤ n.wS * ε := by positivity
  have we : 0 ≤ n.wS * d.e := by positivity
  have hKν : 0 ≤ n.K2 * d.ν := by positivity
  have hKe : n.K2 * d.ν ≤ n.K2 * d.e := by gcongr
  have bK : n.b j * (n.K2 * d.e) ≤ n.bS * (n.K2 * d.e) := by gcongr
  have bKν : n.b j * (n.K2 * d.ν) ≤ n.b j * (n.K2 * d.e) := by gcongr
  have bK0 : 0 ≤ n.b j * (n.K2 * d.ν) := by positivity
  have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + n.wS * ((2 + n.D * n.K2) * d.ν)
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
  have p1 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
  have p2 : 0 ≤ n.wS * ((2 + n.D * n.K2) * d.ν) := by positivity
  have p3 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
  have p4 : 0 ≤ n.bS * (n.K2 * d.ν) := by positivity
  -- the sum over read stores
  have Sγ : ∀ u ∈ Icc r t, |∑ i, n.w j i * d.X (.s i) u - ∑ i, n.w j i * γ i| ≤ n.wS * ε := fun u hu => by
    have q1 := g.sum_w_le j (fun i => d.X (.s i) u - γ i) hε fun i hi => (abs_le.1 (hγ i hi u hu)).2
    have q2 := d.h.sum_w_ge g (κ := ε) j (fun i => d.X (.s i) u - γ i) hε fun i hi => (abs_le.1 (hγ i hi u hu)).1
    simp only [mul_sub, Finset.sum_sub_distrib] at q1 q2
    rw [abs_le]; constructor <;> linarith
  have Zr : |d.X (.z j) r - ∑ i, n.w j i * γ i| ≤ ε + n.wS * ε := by
    have q1 := abs_le.1 (Sγ r ⟨le_rfl, le1.trans le2⟩)
    have q2 := abs_le.1 hE
    unfold E at q2
    rw [abs_le]; constructor <;> linarith
  have Zr' := abs_le.1 Zr
  have Nb : ∀ i u v, r ≤ u → u ≤ v → v ≤ t → |d.N i v - d.N i u| ≤ d.ν := fun i u v h1 h2 h3 =>
    d.hN' (d.at2.trans a0) a2 i u v h1 h2 h3
  -- upper bound for the push during the write
  have Y1u : d.Y (.z j) m - d.Y (.z j) r ≤ G + (1 + n.wS) * ε + (n.b j * (29 * n.K2) + 2 * n.K3) * d.e := by
    have : max 0 (n.b j * d.L - d.X (.z j) r) ≤ G + (1 + n.wS) * ε :=
      max_le (by nlinarith) (by linarith)
    linarith
  have Y1l : G - ((1 + n.wS) * ε + 2 * (n.wS * ε) + (n.b j * (29 * n.K2) + 2 * n.K3) * d.e) ≤
      d.Y (.z j) m - d.Y (.z j) r := by
    have q0 := d.h.mono (.z j) r m a00 le1
    have q1 := d.h.ez j a00 le1
    have q2 := d.h.nonneg (.z j) m (a00.trans le1)
    have q3 := (abs_le.1 (Nb (.z j) r m le_rfl le1 le2)).2
    have q4 := d.h.sum_w_ge g (κ := d.ν) j (fun i => (d.N (.s i) m - d.N (.s i) r)) hν fun i _ => by
      linarith [(abs_le.1 (Nb (.s i) r m le_rfl le1 le2)).1]
    have q5 : ∑ i, n.w j i * ((d.X (.s i) m - d.X (.s i) r) - (d.N (.s i) m - d.N (.s i) r)) =
        (∑ i, n.w j i * d.X (.s i) m - ∑ i, n.w j i * d.X (.s i) r)
          - ∑ i, n.w j i * (d.N (.s i) m - d.N (.s i) r) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have q6 := abs_le.1 (Sγ r ⟨le_rfl, le1.trans le2⟩)
    have q7 := abs_le.1 (Sγ m ⟨le1, le2⟩)
    have q8 := mul_le_mul_of_nonneg_left
      (abs_le.1 (d.S.off _ kr r m a0 le1 (le2.trans a2) (hrs r m le_rfl le2))).1 hl.le
    have q9 := mul_le_mul_of_nonneg_left (abs_le.1 (d.sg_total g (by omega : U < 24))).1 hb
    rw [← hr, ← hm] at q9
    have q10 := mul_le_mul_of_nonneg_left
      (abs_le.1 (d.S.off (U + 1) (by omega) r m a0 le1 (le2.trans a2) (Or.inl le_rfl))).2 hb
    rw [q5, hU, hud] at q1
    have : d.e = d.τ + d.ν := rfl
    rw [← this] at q9
    have wν : n.wS * d.ν ≤ n.wS * ((2 + n.D * n.K2) * d.ν) := by
      refine mul_le_mul_of_nonneg_left ?_ hw
      have : 0 ≤ n.D * n.K2 * d.ν := by positivity
      linarith
    have key : n.b j * d.L - ∑ i, n.w j i * γ i - ((1 + n.wS) * ε + 2 * (n.wS * ε)
        + (n.b j * (29 * n.K2) + 2 * n.K3) * d.e) ≤ d.Y (.z j) m - d.Y (.z j) r := by linarith
    have : G ≤ d.Y (.z j) m - d.Y (.z j) r + ((1 + n.wS) * ε + 2 * (n.wS * ε)
        + (n.b j * (29 * n.K2) + 2 * n.K3) * d.e) := by
      rw [hG]; exact max_le (by positivity) (by linarith)
    linarith
  have Y2 : d.Y (.z j) t - d.Y (.z j) m ≤ 3 * n.K3 * d.ν := by
    have q1 := d.R1 g (a0.trans le1) le2 a2 fun i hi => (ho i hi).sub le1 le_rfl
    have q2 := mul_le_mul_of_nonneg_left
      (abs_le.1 (d.S.off _ kr m t (a0.trans le1) le2 a2 (hrs m t le1 le_rfl))).2 hl.le
    have q3 := mul_le_mul_of_nonneg_left
      (abs_le.1 (d.S.off U (by omega) m t (a0.trans le1) le2 a2 (Or.inr le_rfl))).2 hb
    rw [hU] at q1
    have : n.b j * (n.K2 * d.ν) ≤ n.bS * (n.K2 * d.ν) := by gcongr
    linarith
  have Y2' := d.h.mono (.z j) m t (a00.trans le1) le2
  -- final constants
  have KWe : (3 + 3 * n.wS) * ε + (100 * (n.bS * n.K2) + 10 * n.K3) * d.e ≤ n.KW * (ε + d.e) := by
    have c1 : 1 ≤ (1 + n.bS) * n.K3 * n.K2 := by
      have : 1 ≤ (1 + n.bS) * n.K3 := by nlinarith
      nlinarith
    have c2 : 3 + 3 * n.wS ≤ n.KW := by
      have : (1 + n.wS) * 1 ≤ (1 + n.wS) * ((1 + n.bS) * n.K3 * n.K2) := by gcongr
      unfold Net.KW; nlinarith
    have c3 : 100 * (n.bS * n.K2) + 10 * n.K3 ≤ n.KW := by
      have h1 : n.bS * n.K2 ≤ (1 + n.wS) * (1 + n.bS) * n.K3 * n.K2 := by
        have : n.bS ≤ (1 + n.wS) * (1 + n.bS) * n.K3 := by
          have : n.bS ≤ (1 + n.wS) * (1 + n.bS) := by nlinarith [mul_nonneg hw hbS0]
          have h0 : 0 ≤ (1 + n.wS) * (1 + n.bS) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right this (by linarith)
      have h2 : n.K3 ≤ (1 + n.wS) * (1 + n.bS) * n.K3 * n.K2 := by
        have h3 : 1 ≤ (1 + n.wS) * (1 + n.bS) := by nlinarith [mul_nonneg hw hbS0]
        have h4 : n.K3 ≤ (1 + n.wS) * (1 + n.bS) * n.K3 := by nlinarith
        nlinarith
      unfold Net.KW; nlinarith
    have := mul_le_mul_of_nonneg_right c2 hε
    have := mul_le_mul_of_nonneg_right c3 he
    linarith
  have lt := le1.trans le2
  have S1 := d.s_up g (j := j) a0 lt a2 (hrs r t le_rfl le_rfl)
  have S2 : d.Y (.z j) t - d.Y (.z j) r - n.K3 * d.ν ≤ d.X (.s j) t - d.X (.s j) r := by
    have q1 := d.h.es j a00 lt
    have q2 := mul_le_mul_of_nonneg_left
      (abs_le.1 (d.S.off _ kr r t a0 lt a2 (hrs r t le_rfl le_rfl))).2 hD.le
    have q3 := (abs_le.1 (Nb (.s j) r t le_rfl lt le_rfl)).1
    have q4 := d.h.mono (.s j) r t a00 lt
    linarith
  have s0 := d.h.nonneg (.s j) r a00
  have bKe : n.b j * (29 * n.K2) * d.e ≤ 29 * (n.bS * n.K2) * d.e := by nlinarith
  rw [← hG]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · have q1 := d.h.eE j a00 lt
    have q3 := abs_le.1 (Nb (.z j) r t le_rfl lt le_rfl)
    have q4 := d.h.sum_w_ge g (κ := d.ν) j (fun i => (d.N (.s i) t - d.N (.s i) r)) hν fun i _ => by
      linarith [(abs_le.1 (Nb (.s i) r t le_rfl lt le_rfl)).1]
    have q5 := g.sum_w_le (κ := d.ν) j (fun i => (d.N (.s i) t - d.N (.s i) r)) hν fun i _ =>
      (abs_le.1 (Nb (.s i) r t le_rfl lt le_rfl)).2
    have q6 := abs_le.1 (d.S.off _ kr r t a0 lt a2 (hrs r t le_rfl le_rfl))
    have m1 := mul_le_mul_of_nonneg_left q6.1 hl.le
    have m2 := mul_le_mul_of_nonneg_left q6.2 hl.le
    have t1 := abs_le.1 (d.sg_total g (by omega : U < 24))
    have t2 := abs_le.1 (d.sg_total g (by omega : U + 1 < 24))
    rw [← hr, ← hm] at t1
    rw [← hm, show U + 1 + 1 = U + 2 from rfl, ← ht] at t2
    have o1 := abs_le.1 (d.S.off U (by omega) m t (a0.trans le1) le2 a2 (Or.inr le_rfl))
    have o2 := abs_le.1 (d.S.off (U + 1) (by omega) r m a0 le1 (le2.trans a2) (Or.inl le_rfl))
    have : d.e = d.τ + d.ν := rfl
    rw [← this] at t1 t2
    have b1 : |(sg d.Y U t - sg d.Y U r) - (sg d.Y (U + 1) t - sg d.Y (U + 1) r)| ≤ 54 * (n.K2 * d.e) := by
      rw [abs_le]; constructor <;> linarith
    have b2 := mul_le_mul_of_nonneg_left (abs_le.1 b1).1 hb
    have b3 := mul_le_mul_of_nonneg_left (abs_le.1 b1).2 hb
    rw [hU, hud] at q1
    have wν : n.wS * d.ν ≤ n.wS * ((2 + n.D * n.K2) * d.ν) := by
      refine mul_le_mul_of_nonneg_left ?_ hw
      have : 0 ≤ n.D * n.K2 * d.ν := by positivity
      linarith
    have E' := abs_le.1 hE
    rw [abs_le]; constructor <;> linarith

end TB
end Orthant
