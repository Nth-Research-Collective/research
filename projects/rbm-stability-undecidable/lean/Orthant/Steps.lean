import Orthant.Gates

/-! # Single steps of a turn: before phase 2, write, reset -/

namespace Orthant
open Set Finset
namespace TB
open Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} (d : TB n) (g : n.Good) {j : ι} {r t : ℝ}

/-- The error of a turn. -/
def e (d : TB n) : ℝ := d.τ + d.ν
theorem e0 : 0 ≤ d.e := add_nonneg d.hτ d.hν
theorem νe : d.ν ≤ d.e := by unfold e; linarith [d.hτ]

include g
theorem ops_facts : 1 + n.D * n.K2 ≤ n.K3 ∧ 0 ≤ n.K3 ∧ 1 ≤ n.K2 ∧ 1 ≤ n.K3 := by
  have h1 := K3_le g; have h2 := g.K2_pos; have h3 := g.D0
  have : 0 ≤ n.D * n.K2 := by positivity
  exact ⟨h1.1, h1.2, h2, by linarith⟩

/-- A store outside its reset grows by what its sensor passes. -/
theorem s_up (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3) (ho : d.Out (rsI (n.lev j)) r t) :
    d.X (.s j) t - d.X (.s j) r ≤ d.Y (.z j) t - d.Y (.z j) r + 2 * n.K3 * d.ν := by
  have h0 := d.t20.trans h1
  have e1 := d.h.es j h0 h2
  have e2 := mul_le_mul_of_nonneg_left
    (abs_le.1 (d.S.off _ (rsI_lt (g.lev_lt j)) r t h1 h2 h3 ho)).1 g.D0.le
  have e3 := (d.s_out g h1 h2 h3 ho).2
  have e4 := (abs_le.1 (d.hN' (d.at2.trans h1) h3 (.s j) r t le_rfl h2 le_rfl)).2
  have e5 := mul_le_mul_of_nonneg_right (ops_facts g).1 d.hν
  linarith

/-- `E_j` outside the own write and reset. -/
theorem E_ge (h1 : d.t2 ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.t3)
    (hu : d.Out (upI (n.lev j)) r t) (hr : d.Out (rsI (n.lev j)) r t) :
    d.Y (.z j) t - d.Y (.z j) r - n.K3 * d.ν ≤ E n d.X j t - E n d.X j r ∧
    (d.Out (dnI (n.lev j)) r t →
      E n d.X j t - E n d.X j r ≤ d.Y (.z j) t - d.Y (.z j) r + n.K3 * d.ν) := by
  have h0 := d.t20.trans h1
  have hν := d.hν
  have hK := g.K2_pos
  have hb := g.b0 j
  have hbS := g.b_le j
  have hl := g.lam0
  have hw := g.wS0
  have hD := g.D0
  have hN := d.hN' (d.at2.trans h1) h3
  have kr := rsI_lt (g.lev_lt j)
  have ku := upI_lt (g.lev_lt j)
  have kd := dnI_lt (g.lev_lt j)
  have hKν : 0 ≤ n.K2 * d.ν := by positivity
  have bK : n.b j * (n.K2 * d.ν) ≤ n.bS * (n.K2 * d.ν) := mul_le_mul_of_nonneg_right hbS hKν
  have bK0 : 0 ≤ n.b j * (n.K2 * d.ν) := by positivity
  have lK0 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
  have DK0 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
  have wν0 : 0 ≤ n.wS * d.ν := by positivity
  have wK0 : 0 ≤ n.wS * (n.D * (n.K2 * d.ν)) := by positivity
  have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + 2 * (n.wS * d.ν) + n.wS * (n.D * (n.K2 * d.ν))
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
  have e1 := d.h.eE j h0 h2
  have e3 := abs_le.1 (hN (.z j) r t le_rfl h2 le_rfl)
  have e4 := d.h.sum_w_ge g (κ := d.ν) j (fun i => -(d.N (.s i) t - d.N (.s i) r)) hν fun i _ => by
    linarith [(abs_le.1 (hN (.s i) r t le_rfl h2 le_rfl)).2]
  have e5 := d.h.sum_w_ge g (κ := d.ν) j (fun i => (d.N (.s i) t - d.N (.s i) r)) hν fun i _ => by
    linarith [(abs_le.1 (hN (.s i) r t le_rfl h2 le_rfl)).1]
  simp only [mul_neg, Finset.sum_neg_distrib] at e4
  have o1 := abs_le.1 (d.S.off _ kr r t h1 h2 h3 hr)
  have o2 := abs_le.1 (d.S.off _ ku r t h1 h2 h3 hu)
  have m1 := mul_le_mul_of_nonneg_left o1.1 hl.le
  have m2 := mul_le_mul_of_nonneg_left o1.2 hl.le
  have m3 := mul_le_mul_of_nonneg_left o2.1 hb
  have m4 := mul_le_mul_of_nonneg_left o2.2 hb
  have m5 := mul_le_mul_of_nonneg_left (d.sg_mono g kd h1 h2 h3) hb
  refine ⟨by linarith, fun hd => ?_⟩
  have m6 := mul_le_mul_of_nonneg_left (abs_le.1 (d.S.off _ kd r t h1 h2 h3 hd)).2 hb
  linarith

/-- Before phase 2 almost nothing happens. -/
theorem pre (h1 : d.a ≤ t) (h2 : t ≤ d.t2) :
    d.Y (.z j) t - d.Y (.z j) d.a ≤ max 0 (-E n d.X j d.a) + n.K3 * d.e ∧
    |d.X (.s j) t - d.X (.s j) d.a - (d.Y (.z j) t - d.Y (.z j) d.a)| ≤ 2 * n.K3 * d.e ∧
    |E n d.X j t - E n d.X j d.a - (d.Y (.z j) t - d.Y (.z j) d.a)| ≤ n.K3 * d.e := by
  have h0 := d.ha
  have hν := d.hν
  have he := d.e0
  have hνe := d.νe
  have hK := g.K2_pos
  have hb := g.b0 j
  have hbS := g.b_le j
  have hl := g.lam0
  have hw := g.wS0
  have hD := g.D0
  have hN : ∀ i u, d.a ≤ u → u ≤ t → |d.N i u - d.N i d.a| ≤ d.e := fun i u a1 a2 =>
    (d.hN' le_rfl (h2.trans d.C.h3) i d.a u le_rfl a1 a2).trans hνe
  have hKν : 0 ≤ n.K2 * d.e := by positivity
  have bK : n.b j * (n.K2 * d.e) ≤ n.bS * (n.K2 * d.e) := mul_le_mul_of_nonneg_right hbS hKν
  have bK0 : 0 ≤ n.b j * (n.K2 * d.e) := by positivity
  have lK0 : 0 ≤ n.lam * (n.K2 * d.e) := by positivity
  have DK0 : 0 ≤ n.D * (n.K2 * d.e) := by positivity
  have wν0 : 0 ≤ n.wS * d.e := by positivity
  have wK0 : 0 ≤ n.wS * (n.D * (n.K2 * d.e)) := by positivity
  have K3e : n.K3 * d.e = 2 * d.e + n.D * (n.K2 * d.e) + 2 * (n.wS * d.e) + n.wS * (n.D * (n.K2 * d.e))
      + 3 * (n.lam * (n.K2 * d.e)) + 6 * (n.bS * (n.K2 * d.e)) := by unfold Net.K3; ring
  have sgb : ∀ k u, d.a ≤ u → u ≤ t → |sg d.Y k u - sg d.Y k d.a| ≤ n.K2 * d.e := fun k u a1 a2 =>
    d.S.pre k d.a u le_rfl a1 (a2.trans h2)
  have key : ∀ u, d.a ≤ u → u ≤ t →
      |E n d.X j u - E n d.X j d.a - (d.Y (.z j) u - d.Y (.z j) d.a)| ≤ n.K3 * d.e := fun u a1 a2 => by
    have e1 := d.h.eE j h0 a1
    have e3 := abs_le.1 (hN (.z j) u a1 a2)
    have e4 := d.h.sum_w_ge g (κ := d.e) j (fun i => -(d.N (.s i) u - d.N (.s i) d.a)) he fun i _ => by
      linarith [(abs_le.1 (hN (.s i) u a1 a2)).2]
    have e5 := d.h.sum_w_ge g (κ := d.e) j (fun i => (d.N (.s i) u - d.N (.s i) d.a)) he fun i _ => by
      linarith [(abs_le.1 (hN (.s i) u a1 a2)).1]
    simp only [mul_neg, Finset.sum_neg_distrib] at e4
    have o1 := abs_le.1 (sgb (rsI (n.lev j)) u a1 a2)
    have o2 := abs_le.1 (sgb (upI (n.lev j)) u a1 a2)
    have o3 := abs_le.1 (sgb (dnI (n.lev j)) u a1 a2)
    have m1 := mul_le_mul_of_nonneg_left o1.1 hl.le
    have m2 := mul_le_mul_of_nonneg_left o1.2 hl.le
    have m3 := mul_le_mul_of_nonneg_left o2.1 hb
    have m4 := mul_le_mul_of_nonneg_left o2.2 hb
    have m5 := mul_le_mul_of_nonneg_left o3.1 hb
    have m6 := mul_le_mul_of_nonneg_left o3.2 hb
    rw [abs_le]; constructor <;> linarith
  have hm := le_max_left 0 (-E n d.X j d.a)
  have hm' := le_max_right 0 (-E n d.X j d.a)
  refine ⟨push_le' (d.h.refl (.z j)) h0 h1 (by linarith) fun u hu hz => ?_, ?_, key t h1 le_rfl⟩
  · have e1 := abs_le.1 (key u hu.1 hu.2)
    have e2 : E n d.X j u ≤ 0 := by
      unfold E; rw [hz]
      have : 0 ≤ ∑ i, n.w j i * d.X (.s i) u :=
        Finset.sum_nonneg fun i _ => mul_nonneg (g.w0 j i) (d.h.nonneg _ _ (h0.trans hu.1))
      linarith
    linarith
  · have hv : d.Y (.s j) t - d.Y (.s j) d.a ≤ d.e + n.D * (n.K2 * d.e) := by
      refine (d.h.refl (.s j)).push_le h0 h1 (by linarith) fun u hu _ => ?_
      have e1 := d.h.es j h0 hu.1
      have e2 := (d.h.refl (.s j)).eq d.a u h0 hu.1
      have e3 := d.h.mono (.z j) d.a u h0 hu.1
      have e4 := mul_le_mul_of_nonneg_left (abs_le.1 (sgb (rsI (n.lev j)) u hu.1 hu.2)).2 hD.le
      have e5 := (abs_le.1 (hN (.s j) u hu.1 hu.2)).1
      have e6 := d.h.nonneg (.s j) d.a h0
      beta_reduce at e1 e2 ⊢
      linarith
    have e1 := d.h.es j h0 h1
    have e4 := abs_le.1 (sgb (rsI (n.lev j)) t h1 le_rfl)
    have m1 := mul_le_mul_of_nonneg_left e4.1 hD.le
    have m2 := mul_le_mul_of_nonneg_left e4.2 hD.le
    have e5 := abs_le.1 (hN (.s j) t h1 le_rfl)
    have e6 := d.h.mono (.s j) d.a t h0 h1
    rw [abs_le]; constructor <;> linarith

/-- During the own reset, with no read store falling, the input of the store falls at rate `D - λ` at least. -/
theorem rs_input (h1 : d.σ (rsI (n.lev j)) ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.σ (rsI (n.lev j) + 1))
    (ho : ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t) :
    d.Y (.z j) t - d.Y (.z j) r ≤
        n.lam * (sg d.Y (rsI (n.lev j)) t - sg d.Y (rsI (n.lev j)) r) + 3 * n.K3 * d.ν := by
  have kr := rsI_lt (g.lev_lt j)
  have ku := upI_lt (g.lev_lt j)
  have h1' := (d.σ_ge (by omega : rsI (n.lev j) ≤ 25)).trans h1
  have h3' := h3.trans (d.σ_le (by omega))
  have hu : d.Out (upI (n.lev j)) r t := by
    have : upI (n.lev j) < rsI (n.lev j) ∨ rsI (n.lev j) < upI (n.lev j) := by
      unfold upI rsI; have := g.lev_lt j; split_ifs <;> omega
    rcases this with h | h
    · exact Or.inr ((d.σ_mono (by omega) (by omega)).trans h1)
    · exact Or.inl (h3.trans (d.σ_mono (by omega) (by omega)))
  have e1 := d.R1 g h1' h2 h3' ho
  have e2 := mul_le_mul_of_nonneg_left (abs_le.1 (d.S.off _ ku r t h1' h2 h3' hu)).2 (g.b0 j)
  have hKν : 0 ≤ n.K2 * d.ν := mul_nonneg (by linarith [g.K2_pos]) d.hν
  have e3 : n.b j * (n.K2 * d.ν) ≤ n.K3 * d.ν := by
    have := mul_le_mul_of_nonneg_right (g.b_le j) hKν
    have := g.D0; have := g.wS0; have := g.lam0; have := g.bS0; have := g.K2_pos; have := d.hν
    have m1 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
    have m2 : 0 ≤ n.wS * ((2 + n.D * n.K2) * d.ν) := by positivity
    have m3 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
    have m4 : 0 ≤ n.bS * (n.K2 * d.ν) := by positivity
    have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + n.wS * ((2 + n.D * n.K2) * d.ν)
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
    linarith
  linarith

/-- Input of the store during its own reset. -/
theorem rs_store (h1 : d.σ (rsI (n.lev j)) ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.σ (rsI (n.lev j) + 1))
    (ho : ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t) :
    d.X (.s j) t - d.X (.s j) r - (d.Y (.s j) t - d.Y (.s j) r) ≤
      -(n.D - n.lam) * (sg d.Y (rsI (n.lev j)) t - sg d.Y (rsI (n.lev j)) r) + 4 * n.K3 * d.ν := by
  have kr := rsI_lt (g.lev_lt j)
  have h1' := (d.σ_ge (by omega : rsI (n.lev j) ≤ 25)).trans h1
  have h3' := h3.trans (d.σ_le (by omega))
  have e1 := d.h.es j (d.t20.trans h1') h2
  have e2 := d.rs_input g h1 h2 h3 ho
  have e3 := (abs_le.1 (d.hN' (d.at2.trans h1') h3' (.s j) r t le_rfl h2 le_rfl)).2
  have e4 := mul_le_mul_of_nonneg_right (ops_facts g).2.2.2 d.hν
  linarith

/-- After a zero during its reset a store stays near `0`. -/
theorem rs_zero (h1 : d.σ (rsI (n.lev j)) ≤ r) (h2 : r ≤ t) (h3 : t ≤ d.σ (rsI (n.lev j) + 1))
    (ho : ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) r t) (hz : d.X (.s j) r = 0) :
    d.X (.s j) t ≤ 7 * n.K3 * d.ν := by
  have kr := rsI_lt (g.lev_lt j)
  have h1' := (d.σ_ge (by omega : rsI (n.lev j) ≤ 25)).trans h1
  have h3' := h3.trans (d.σ_le (by omega))
  have h0 := d.t20.trans h1'
  have key : ∀ u ∈ Icc r t, d.X (.s j) t - d.X (.s j) u - (d.Y (.s j) t - d.Y (.s j) u) ≤
      7 * n.K3 * d.ν := fun u hu => by
    have e1 := d.rs_store g (h1.trans hu.1) hu.2 h3 fun i hi => (ho i hi).sub hu.1 le_rfl
    have hDl : 0 ≤ n.D - n.lam := by linarith [g.D_ge', g.Q2]
    have e2 := mul_le_mul_of_nonneg_left (d.sg_mono g kr (h1'.trans hu.1) hu.2 h3') hDl
    have hKν : 0 ≤ n.K2 * d.ν := mul_nonneg (by linarith [g.K2_pos]) d.hν
    have e3 := mul_nonneg g.lam0.le hKν
    have e4 := mul_le_mul_of_nonneg_right (ops_facts g).1 d.hν
    linarith [d.hν]
  refine (d.h.refl (.s j)).val_le h0 h2 ?_ fun u hu _ => ?_
  · have e1 := key r ⟨le_rfl, h2⟩
    have e2 := (d.h.refl (.s j)).eq r t h0 h2
    beta_reduce at e2 ⊢; linarith
  · have e1 := key u hu
    have e2 := (d.h.refl (.s j)).eq u t (h0.trans hu.1) hu.2
    beta_reduce at e2 ⊢; linarith

/-- A store that is not too large is emptied by its reset. -/
theorem rs_empty (ho : ∀ i, n.w j i ≠ 0 →
      d.Out (rsI (n.lev i)) (d.σ (rsI (n.lev j))) (d.σ (rsI (n.lev j) + 1)))
    (hs : d.X (.s j) (d.σ (rsI (n.lev j))) ≤ (n.D - n.lam) * (d.L - 26 * n.K2 * d.e) - 4 * n.K3 * d.ν) :
    ∃ u ∈ Icc (d.σ (rsI (n.lev j))) (d.σ (rsI (n.lev j) + 1)), d.X (.s j) u = 0 := by
  have kr := rsI_lt (g.lev_lt j)
  have h2 := d.S.le (rsI (n.lev j)) (by omega)
  have h0 := d.t20.trans (d.σ_ge (by omega : rsI (n.lev j) ≤ 25))
  by_contra hc
  push Not at hc
  have hp : ∀ u ∈ Icc (d.σ (rsI (n.lev j))) (d.σ (rsI (n.lev j) + 1)), 0 < d.X (.s j) u := fun u hu =>
    lt_of_le_of_ne (d.h.nonneg _ u (h0.trans hu.1)) (Ne.symm (hc u hu))
  have e1 := d.rs_store g le_rfl h2 le_rfl ho
  have e2 := d.h.flat _ _ _ h0 h2 hp
  have e3 := (abs_le.1 (d.sg_total g kr)).1
  have hDl : 0 ≤ n.D - n.lam := by linarith [g.D_ge', g.Q2]
  have e4 := mul_le_mul_of_nonneg_left e3 hDl
  have e5 := hp _ ⟨h2, le_rfl⟩
  have e6 : d.e = d.τ + d.ν := rfl
  rw [e6] at hs
  linarith

/-- The write interval: upper bound for what the sensor passes to the store. -/
theorem up_le (h2 : d.σ (upI (n.lev j)) ≤ t) (h3 : t ≤ d.σ (upI (n.lev j) + 1))
    (ho : ∀ i, n.w j i ≠ 0 → d.Out (rsI (n.lev i)) (d.σ (upI (n.lev j))) t) :
    d.Y (.z j) t - d.Y (.z j) (d.σ (upI (n.lev j))) ≤
      max 0 (n.b j * d.L - d.X (.z j) (d.σ (upI (n.lev j)))) + (n.b j * (29 * n.K2) + 2 * n.K3) * d.e := by
  have kr := rsI_lt (g.lev_lt j)
  have ku := upI_lt (g.lev_lt j)
  have kd := dnI_lt (g.lev_lt j)
  obtain ⟨r, hr⟩ : ∃ r, r = d.σ (upI (n.lev j)) := ⟨_, rfl⟩
  have htot := (abs_le.1 (d.sg_total g ku)).2
  have h1 : d.t2 ≤ r := by rw [hr]; exact d.σ_ge (by omega)
  have h3' := h3.trans (d.σ_le (by omega))
  have h0 := d.t20.trans h1
  have hν := d.hν
  have hνe := d.νe
  have he := d.e0
  have hK := g.K2_pos
  have hb := g.b0 j
  have hbS := g.b_le j
  have hl := g.lam0
  have hw := g.wS0
  have hD := g.D0
  have hrs : d.Out (rsI (n.lev j)) r t := by
    have : upI (n.lev j) < rsI (n.lev j) ∨ rsI (n.lev j) < upI (n.lev j) := by
      unfold upI rsI; have := g.lev_lt j; split_ifs <;> omega
    rcases this with h | h
    · exact Or.inl (h3.trans (d.σ_mono (by omega) (by omega)))
    · exact Or.inr (by rw [hr]; exact d.σ_mono (by omega) (by omega))
  rw [← hr] at htot ho ⊢
  rw [← hr] at h2
  have hKν : 0 ≤ n.K2 * d.ν := by positivity
  have bK : n.b j * (n.K2 * d.ν) ≤ n.bS * (n.K2 * d.ν) := mul_le_mul_of_nonneg_right hbS hKν
  have bK0 : 0 ≤ n.b j * (n.K2 * d.ν) := by positivity
  have lK0 : 0 ≤ n.lam * (n.K2 * d.ν) := by positivity
  have wK0 : 0 ≤ n.wS * ((2 + n.D * n.K2) * d.ν) := by positivity
  have DK0 : 0 ≤ n.D * (n.K2 * d.ν) := by positivity
  have K3e : n.K3 * d.ν = 2 * d.ν + n.D * (n.K2 * d.ν) + n.wS * ((2 + n.D * n.K2) * d.ν)
      + 3 * (n.lam * (n.K2 * d.ν)) + 6 * (n.bS * (n.K2 * d.ν)) := by unfold Net.K3; ring
  have K3ν : n.K3 * d.ν ≤ n.K3 * d.e := mul_le_mul_of_nonneg_left hνe (ops_facts g).2.1
  have bKe : n.b j * (n.K2 * d.ν) ≤ n.b j * (n.K2 * d.e) := by gcongr
  have hm := le_max_left 0 (n.b j * d.L - d.X (.z j) r)
  have hm' := le_max_right 0 (n.b j * d.L - d.X (.z j) r)
  refine push_le' (d.h.refl (.z j)) h0 h2 (by linarith) fun u hu hz => ?_
  have u3 := hu.2.trans h3'
  have hN' := d.hN' (d.at2.trans h1) u3
  have e1 := d.h.ez j h0 hu.1
  have e3 := (abs_le.1 (hN' (.z j) r u le_rfl hu.1 le_rfl)).1
  have e4 := d.h.sum_w_ge g (κ := (2 + n.D * n.K2) * d.ν) j
    (fun i => (d.X (.s i) u - d.X (.s i) r) - (d.N (.s i) u - d.N (.s i) r)) (by positivity) fun i hi => by
      have f1 := (d.s_out g h1 hu.1 u3 ((ho i hi).sub le_rfl hu.2)).1
      have f2 := (abs_le.1 (hN' (.s i) r u le_rfl hu.1 le_rfl)).2
      linarith
  have m3 := mul_le_mul_of_nonneg_left
    (abs_le.1 (d.S.off _ kr r u h1 hu.1 u3 (hrs.sub le_rfl hu.2))).2 hl.le
  have q1 := d.sg_mono g ku (h1.trans hu.1) (hu.2.trans h3) (d.σ_le (by omega))
  have q2 : sg d.Y (upI (n.lev j)) u - sg d.Y (upI (n.lev j)) r ≤
      d.L + 26 * n.K2 * d.e + 3 * n.K2 * d.ν := by unfold e; linarith
  have m4 := mul_le_mul_of_nonneg_left q2 hb
  have m5 := mul_le_mul_of_nonneg_left (d.sg_mono g kd h1 hu.1 u3) hb
  beta_reduce at e1 e4
  linarith

end TB
end Orthant
