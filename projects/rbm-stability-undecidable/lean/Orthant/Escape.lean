import Orthant.EscVal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Proposition 7.1: one turn of the escaping path -/

namespace Orthant
open Set

/-- `x^{-1/4}`. -/
noncomputable def hh (x : ℝ) : ℝ := x ^ (-(1 / 4) : ℝ)

theorem hh_pos {x : ℝ} (h : 0 < x) : 0 < hh x := Real.rpow_pos_of_pos h _
theorem hh4 {x : ℝ} (h : 0 < x) : x * hh x ^ 4 = 1 := by
  unfold hh; rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ h.ne']
theorem hh_le {x z : ℝ} (h : 0 < x) (hz : 0 < z) (h1 : 1 ≤ x * z ^ 4) : hh x ≤ z := by
  by_contra hcon
  have := pow_lt_pow_left₀ (not_le.1 hcon) hz.le (by norm_num : (4 : ℕ) ≠ 0)
  have := mul_lt_mul_of_pos_left this h
  rw [hh4 h] at this; linarith
theorem xhh {x : ℝ} (h : 0 < x) : x * hh x = x ^ (3 / 4 : ℝ) := by
  unfold hh; nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add h]; norm_num
theorem xhh_mono {x y : ℝ} (h : 0 < x) (hxy : x ≤ y) : x * hh x ≤ y * hh y := by
  rw [xhh h, xhh (h.trans_le hxy)]; exact Real.rpow_le_rpow h.le hxy (by norm_num)
theorem pow_seven {x y : ℝ} (h : 0 < x) (h0 : 0 ≤ y) (hxy : y ≤ 7 * x) : y ^ (3 / 4 : ℝ) ≤ 7 * (x * hh x) := by
  rw [xhh h]
  calc y ^ (3 / 4 : ℝ) ≤ (7 * x) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow h0 hxy (by norm_num)
    _ = 7 ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) h.le
    _ ≤ 7 * x ^ (3 / 4 : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h.le _)
      calc (7 : ℝ) ^ (3 / 4 : ℝ) ≤ 7 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 7 := Real.rpow_one 7

theorem Clean.mono {ι : Type} [Fintype ι] {n : Net ℝ ι} {X : Crd ι → ℝ → ℝ} {t τ τ' : ℝ} (h : Clean n X t τ) (hτ : τ ≤ τ') :
    Clean n X t τ' :=
  ⟨h.C0.trans hτ, h.C2.trans hτ, fun k => (h.T k).trans hτ, fun j hj => ⟨(h.gate j hj).1.trans hτ, (h.gate j hj).2.trans hτ⟩, h.mem⟩

variable {St Br Rg : Type} [Fintype St] [Fintype Br] [Fintype Rg] [DecidableEq St] [DecidableEq Br] [DecidableEq Rg]
  {m : AM ℝ St Br Rg} {A th : ℝ}

/-- An infinite `0`-run `(β, u)` with weights `W`, as given by Proposition 6.1 (b). -/
structure AM.Esc (m : AM ℝ St Br Rg) (A C Λ : ℝ) (β : ℕ → Br) (u W : ℕ → Rg → ℝ) : Prop where
  C1 : 1 ≤ C
  L1 : 1 ≤ Λ
  AL : A = 16 * Λ ^ 4
  nn : ∀ k i, 0 ≤ u k i
  bx : ∀ k i, m.lo (β k) i ≤ u k i ∧ u k i ≤ m.hi (β k) i
  st : ∀ k, m.src (β (k + 1)) = m.tgt (β k)
  up : ∀ k i, u (k + 1) i = m.a (β k) i * u k i + m.c (β k) i
  W1 : ∀ k i, 1 ≤ W k i
  Wa : ∀ k i, m.a (β k) i * W (k + 1) i ≤ W k i
  WC : ∀ k i, W k i ≤ C * Λ ^ k

/-- The state at the start of turn `k`, at time `t`. -/
structure Esc1 (m : AM ℝ St Br Rg) (A th : ℝ) (β : ℕ → Br) (u W : ℕ → Rg → ℝ) (X : Crd (Gate St Br Rg) → ℝ → ℝ)
    (Kt K1 K2 K3 ϱ : ℝ) (k : ℕ) (t L : ℝ) : Prop where
  hL : L = (m.net A th).B * X .C1 t
  t0 : 0 ≤ t
  t4 : t ≤ 4 * L
  cl : Clean (m.net A th) X t (14 * Kt * (L * hh L))
  gr : A ^ k * ϱ * (1 / 2 + (1 / 2) ^ k / 2) ≤ L
  c : X .c t ≤ K1 * (L * hh L)
  e : X (.s (.mem (m.src (β k)) .e)) t ≤ K1 * (L * hh L)
  o : ∀ σ, σ ≠ m.src (β k) → X (.s (.mem σ .l)) t ≤ K1 * (L * hh L)
  dl : |L - X (.s (.mem (m.src (β k)) .l)) t| ≤ K2 * (L * hh L)
  dr : ∀ i, W k i * (1 / 2 + (1 / 2) ^ k / 2) * |X (.s (.mem (m.src (β k)) (.r i))) t - u k i * X (.s (.mem (m.src (β k)) .l)) t|
    ≤ K3 * hh ϱ * (1 - (1 / 2) ^ k) * L

theorem absmax {z z0 δ : ℝ} (h : |z - z0| ≤ δ) (h0 : 0 ≤ z0) : |max 0 z - z0| ≤ δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_le]
  rcases le_total z 0 with hz | hz
  · rw [max_eq_left hz]; constructor <;> linarith
  · rw [max_eq_right hz]; constructor <;> linarith

namespace Esc1
variable {C Λ : ℝ} {β : ℕ → Br} {u W : ℕ → Rg → ℝ} {X Y N : Crd (Gate St Br Rg) → ℝ → ℝ} {Kt K1 K2 K3 ϱ : ℝ} {k : ℕ} {t L : ℝ}
  (f : Fits m A th) (run : m.Esc A C Λ β u W) (ϱ1 : 1 ≤ ϱ)
  (s : Esc1 m A th β u W X Kt K1 K2 K3 ϱ k t L)
include run ϱ1 s

theorem Lpos : 0 < L ∧ ϱ ≤ L ∧ 2 ^ k * (ϱ / 2) ≤ L ∧ hh L ≤ 2 * hh ϱ * (1 / 2) ^ k / Λ ^ k ∧ hh L ≤ 2 * hh ϱ * (1 / 2) ^ k := by
  have L0 : 0 < Λ := by linarith [run.L1]
  have A16 : 16 ≤ A := by rw [run.AL]; linarith [one_le_pow₀ (n := 4) run.L1]
  have p0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have e1 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  have t1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h1 : (2 : ℝ) ^ k ≤ A ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
  have h2 : 2 ^ k * ϱ * (1 / 2 + (1 / 2) ^ k / 2) ≤ L :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) (by positivity)).trans s.gr
  have h3 : 2 ^ k * ϱ * (1 / 2 + (1 / 2) ^ k / 2) = 2 ^ k * (ϱ / 2) + ϱ / 2 := by linear_combination ϱ / 2 * e1
  have h4 : 1 * (ϱ / 2) ≤ 2 ^ k * (ϱ / 2) := mul_le_mul_of_nonneg_right t1 (by linarith)
  have Lp : 0 < L := by linarith
  have hr := hh_pos (show 0 < ϱ by linarith)
  have key : hh L ≤ 2 * hh ϱ * (1 / 2) ^ k / Λ ^ k := by
    refine hh_le Lp (by positivity) ?_
    have : A ^ k * ϱ * (1 / 2) ≤ L := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) s.gr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    have e2 : A ^ k = 16 ^ k * (Λ ^ k) ^ 4 := by rw [run.AL, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 k]
    have e3 : (16 : ℝ) ^ k * ((1 / 2) ^ k) ^ 4 = 1 := by
      rw [← pow_mul, mul_comm k 4, pow_mul, ← mul_pow]; norm_num
    have e4 := hh4 (show 0 < ϱ by linarith)
    have Lk : 0 < Λ ^ k := by positivity
    rw [e2]
    have : 16 ^ k * (Λ ^ k) ^ 4 * ϱ * (1 / 2) * (2 * hh ϱ * (1 / 2) ^ k / Λ ^ k) ^ 4
        = 8 * (16 ^ k * ((1 / 2) ^ k) ^ 4) * (ϱ * hh ϱ ^ 4) := by field_simp; ring
    rw [this, e3, e4]; norm_num
  refine ⟨Lp, by linarith, by linarith, key, key.trans (div_le_self (by positivity) (one_le_pow₀ run.L1))⟩

include f in
set_option maxHeartbeats 1000000 in
/-- One turn. -/
theorem step {K4 d : ℝ} (h : Sol (m.net A th) X Y N) (hN : ∀ i t, 0 ≤ t → |N i t| ≤ (ϱ + t) ^ (3 / 4 : ℝ)) (kt1 : 1 ≤ Kt)
    (HT : ∀ a τ ν, 0 ≤ a → 0 ≤ τ → 0 ≤ ν → 0 < (m.net A th).B * X .C1 a → Clean (m.net A th) X a τ →
      Osc N ν a (a + 2 * ((m.net A th).B * X .C1 a)) → Kt * (τ + ν) ≤ (m.net A th).B * X .C1 a →
      ∃ b, TurnEnd (m.net A th) X Kt a b τ ν)
    (e1 : K1 = 14 * Kt * (Kt + 1)) (e4 : K4 = K1 + 2 * (Fintype.card St + 1) * K1) (e2 : K2 = 5 / 2 * (K4 + K1))
    (e3 : K3 = 8 * K1 * C * Λ) (d0 : 0 ≤ d) (hd : (2 * Fintype.card Rg + 1) * d ≤ th) (s1 : 2 * K1 * hh ϱ ≤ d)
    (s3 : 2 * K3 * hh ϱ ≤ d) (s5 : 8 * (K2 + K4) * hh ϱ ≤ 1) :
    ∃ t' L', Esc1 m A th β u W X Kt K1 K2 K3 ϱ (k + 1) t' L' ∧ t + L / 2 ≤ t' ∧
      ∀ r ∈ Icc t t', L / Kt ≤ X .C0 r + X .C1 r + X .C2 r := by
  obtain ⟨Lp, L1, L2, hh1, hh2⟩ := s.Lpos run ϱ1
  obtain ⟨hL, t0, t4, cl, gr, hc, he, ho, dl, dr⟩ := s
  have g := f.good
  have A16 : 16 ≤ A := by rw [run.AL]; linarith [one_le_pow₀ (n := 4) run.L1]
  have L0 : 0 < Λ := by linarith [run.L1]
  have C0 : 0 < C := by linarith [run.C1]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = hh ϱ := ⟨_, rfl⟩
  have ε0 : 0 < ε := hε ▸ hh_pos (by linarith)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (1 / 2) ^ k := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have p1 : p ≤ 1 := by rw [hp]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η, η = hh L := ⟨_, rfl⟩
  have η0 : 0 < η := hη ▸ hh_pos Lp
  rw [← hε] at s1 s3 s5
  rw [← hη, ← hε, ← hp] at hh1 hh2
  rw [← hη] at cl hc he ho dl
  rw [← hp] at gr
  simp only [← hε, ← hp] at dr
  have K10 : 0 < K1 := by rw [e1]; positivity
  have K40 : 0 < K4 := by rw [e4]; positivity
  have K20 : 0 < K2 := by rw [e2]; positivity
  have K30 : 0 < K3 := by rw [e3]; positivity
  have η2 : η ≤ 2 * ε := hh2.trans (mul_le_of_le_one_right (by positivity) p1)
  have d1 : d ≤ 1 / 32 := by
    have : (0 : ℝ) ≤ Fintype.card Rg * d := by positivity
    linarith [f.th1]
  have small : ∀ {K : ℝ}, 0 < K → K * (L * η) ≤ K * (2 * ε) * L := fun {K} hK => by
    have := mul_le_mul_of_nonneg_left η2 (mul_pos hK Lp).le; linarith
  have b1 : K1 * (L * η) ≤ d * L := (small K10).trans (mul_le_mul_of_nonneg_right (by linarith) Lp.le)
  have dL : d * L ≤ 1 / 32 * L := mul_le_mul_of_nonneg_right d1 Lp.le
  have b2 : K2 * (L * η) ≤ L / 4 := (small K20).trans (by
    have := mul_le_mul_of_nonneg_right (show K2 * (2 * ε) ≤ 1 / 4 by nlinarith) Lp.le; linarith)
  have Lη : 0 < L * η := mul_pos Lp η0
  -- the turn
  have osc : Osc N (14 * (L * η)) t (t + 2 * L) := fun i a b h1 h2 h3 => by
    have k1 := (hN i a (by linarith)).trans (pow_seven Lp (by linarith) (by linarith))
    have k2 := (hN i b (by linarith)).trans (pow_seven Lp (by linarith) (by linarith))
    rw [← hη] at k1 k2
    have := abs_sub (N i b) (N i a); linarith
  have eE : Kt * (14 * Kt * (L * η) + 14 * (L * η)) = K1 * (L * η) := by rw [e1]; ring
  obtain ⟨b, E⟩ := HT t (14 * Kt * (L * η)) (14 * (L * η)) t0 (by positivity) (by positivity) (hL ▸ Lp) cl (hL ▸ osc)
    (by rw [eE, ← hL]; linarith)
  obtain ⟨⟨T1, T2⟩, -, E1, -, E2, E3, -, E4, E5⟩ := E
  rw [eE] at E2 E3 E4
  simp only [← hL] at T1 T2 E2 E3 E4 E5
  obtain ⟨x, hx⟩ : ∃ x : Gate St Br Rg → ℝ, x = fun j => X (.s j) t := ⟨_, rfl⟩
  have xs : ∀ j, X (.s j) t = x j := fun j => by rw [hx]
  have x0 : ∀ j, 0 ≤ x j := fun j => by rw [hx]; exact h.nonneg _ _ t0
  rw [← hx] at E2 E3 E4
  simp only [xs] at he ho dl dr
  -- the data of the turn
  have q0 : (1 / 2 : ℝ) ≤ 1 / 2 + p / 2 := by linarith
  have Δ : ∀ i, |x (.mem (m.src (β k)) (.r i)) - u k i * x (.mem (m.src (β k)) .l)| ≤ d * L := fun i => by
    have h1 : 1 / 2 ≤ W k i * (1 / 2 + p / 2) := by nlinarith [run.W1 k i]
    have h2 := (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (dr i)
    have h3 : K3 * ε * (1 - p) * L ≤ K3 * ε * L := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith)) Lp.le
    have := mul_le_mul_of_nonneg_right s3 Lp.le
    linarith
  have FR := fun σ => f.F_run Lp x0 (β k) (run.bx k) hd d0 (dl.trans b2) Δ (he.trans b1)
    (fun σ hσ => (ho σ hσ).trans (by linarith)) σ
  obtain ⟨l, hl⟩ : ∃ l, l = x (.mem (m.src (β k)) .l) := ⟨_, rfl⟩
  rw [← hl] at dl
  simp only [← hl] at Δ dr FR
  obtain ⟨dl1, dl2⟩ := abs_le.1 dl
  have l0 : 0 ≤ l := hl ▸ x0 _
  -- `φ`
  have φF : (m.net A th).phi ((m.net A th).F L x) = A * l := by
    rw [Fits.phi_eq]; simp only [(FR _).1]; simp
  have φx : |(m.net A th).phi x - l| ≤ Fintype.card St * (K1 * (L * η)) := by
    rw [Fits.phi_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (m.src (β k))), ← hl, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun σ _ => x0 _)]
    refine (Finset.sum_le_sum fun σ hσ => ho σ (Finset.ne_of_mem_erase hσ)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.card_erase_le).trans (Finset.card_univ).le
  obtain ⟨φ1, φ2⟩ := abs_le.1 φx
  have c0 := h.nonneg .c t t0
  have Mη := g.Mη; have MA := g.MA; have M1 := g.Mpos; have M2 := g.M_le; have ηp := g.ηpos
  change _ * (A - 1) = A - 3 / 5 at MA
  obtain ⟨M, hM⟩ : ∃ M, M = (m.net A th).M := ⟨_, rfl⟩
  obtain ⟨et, het⟩ : ∃ et, et = (m.net A th).η := ⟨_, rfl⟩
  rw [← hM] at Mη MA M1 M2; rw [← het] at Mη ηp
  rw [φF, ← het] at E2 E4
  rw [← hM] at E2
  obtain ⟨L', hL'⟩ : ∃ L', L' = (m.net A th).B * X .C1 b := ⟨_, rfl⟩
  rw [← hL'] at E2
  obtain ⟨e, he'⟩ : ∃ e, e = L * η := ⟨_, rfl⟩
  have e0 : 0 < e := he' ▸ Lη
  rw [← he'] at b1 b2 φx E1 E2 E3 E4 dl1 dl2 φ1 φ2 hc
  have cS : (0 : ℝ) ≤ Fintype.card St * (K1 * e) := by positivity
  have z0 : 0 ≤ et * L + (A - 1) * l := add_nonneg (mul_nonneg ηp.le Lp.le) (mul_nonneg (by linarith) l0)
  have am := absmax (z := et * L + A * l - (m.net A th).phi x - X .c t) (z0 := et * L + (A - 1) * l)
    (δ := (Fintype.card St + 1) * (K1 * e)) (by rw [abs_le]; constructor <;> linarith) z0
  have LL : |L' - (3 / 5 * L + (A - 3 / 5) * l)| ≤ K4 * e := by
    have h1 : |M * max 0 (et * L + A * l - (m.net A th).phi x - X .c t) - M * (et * L + (A - 1) * l)| ≤
        2 * ((Fintype.card St + 1) * (K1 * e)) := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul (by linarith) am (abs_nonneg _) (by norm_num)
    have h2 : M * (et * L + (A - 1) * l) = L / 10 + (A - 3 / 5) * l := by linear_combination L * Mη + l * MA
    rw [h2] at h1
    obtain ⟨a1, a2⟩ := abs_le.1 h1; obtain ⟨a3, a4⟩ := abs_le.1 E2
    rw [e4, abs_le]; constructor <;> linarith
  obtain ⟨LL1, LL2⟩ := abs_le.1 LL
  -- growth
  have small2 : (K2 + K4) * e ≤ p / 4 * L := by
    have h1 : (K2 + K4) * η ≤ p / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hh2 (by linarith : 0 ≤ K2 + K4)
      have h2 := mul_le_mul_of_nonneg_right s5 p0.le
      linarith
    have := mul_le_mul_of_nonneg_right h1 Lp.le
    rw [he']; linarith
  have G1 : A * L * (1 - p / 4) ≤ L' := by
    have h1 := mul_le_mul_of_nonneg_left dl2 (by linarith : 0 ≤ A - 3 / 5)
    have h2 : (A - 3 / 5) * (K2 * e) + K4 * e ≤ A * ((K2 + K4) * e) := by
      have : 0 ≤ K2 * e := by positivity
      have : 1 * (K4 * e) ≤ A * (K4 * e) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h3 := mul_le_mul_of_nonneg_left small2 (by linarith : 0 ≤ A)
    linarith
  have G2 : 2 * L ≤ L' := by
    have : 16 * L * (3 / 4) ≤ A * L * (1 - p / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right A16 Lp.le) (by linarith) (by norm_num) (by positivity)
    linarith
  have G3 : A * L * (1 / 2 + p / 4) ≤ L' * (1 / 2 + p / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right G1 (by linarith))
    have : 0 ≤ A * L * (p * (1 - p)) := mul_nonneg (by positivity) (mul_nonneg p0.le (by linarith))
    linarith
  have pk : ((1 : ℝ) / 2) ^ (k + 1) = p / 2 := by rw [pow_succ, ← hp]; ring
  have L'p : 0 < L' := by linarith
  have ee : e ≤ L' * hh L' := by rw [he', hη]; exact xhh_mono Lp (by linarith)
  have mem := fun σ y => E3 (.mem σ y) rfl
  have mK : ∀ {K : ℝ}, 0 ≤ K → K * e ≤ K * (L' * hh L') := fun hK => mul_le_mul_of_nonneg_left ee hK
  have ml := mem (m.src (β (k + 1))) .l
  rw [(FR _).1, if_pos (run.st k).symm] at ml
  obtain ⟨ml1, ml2⟩ := abs_le.1 ml
  refine ⟨b, L', ⟨hL', by linarith, by linarith, E1.mono ?_, ?_, ?_, ?_, fun σ hσ => ?_, ?_, fun i => ?_⟩, T1, E5⟩
  · have := mK (K := 14 * Kt) (by positivity); linarith
  · rw [pk, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left gr (by linarith : 0 ≤ A)
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 / 2 + p / 4)
    have h3 : A ^ k * A * ϱ * (1 / 2 + p / 2 / 2) * (1 / 2 + p / 2) ≤ L' * (1 / 2 + p / 2) := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  · refine le_trans (E4 ?_) ?_
    · have h1 : L * (3 / 4) ≤ l := by linarith
      have h2 : 15 * l ≤ (A - 1) * l := mul_le_mul_of_nonneg_right (by linarith) l0
      have h3 : 0 ≤ et * L := by positivity
      have h4 : (Fintype.card St + 1) * (K1 * e) ≤ K4 * e := by
        rw [e4]; have : 0 ≤ K1 * e := by positivity
        linarith
      have h5 : K4 * e ≤ (K2 + K4) * e := by have : 0 ≤ K2 * e := by positivity
                                             linarith
      have h6 : p / 4 * L ≤ L / 4 := by have := mul_le_mul_of_nonneg_right p1 Lp.le; linarith
      linarith
    · have h1 : Kt * (14 * e) ≤ K1 * e := by rw [e1]; have : 0 ≤ Kt * Kt * e := by positivity
                                             linarith
      exact h1.trans (mK K10.le)
  · have := mem (m.src (β (k + 1))) .e
    rw [(FR _).2.2, sub_zero] at this
    exact ((abs_le.1 this).2).trans (mK K10.le)
  · have := mem σ .l
    rw [(FR _).1, if_neg (fun h => hσ (by rw [run.st, h])), sub_zero] at this
    exact ((abs_le.1 this).2).trans (mK K10.le)
  · refine le_trans ?_ (mK K20.le)
    have h1 : K2 * e = 3 / 5 * (K2 * e) + K4 * e + K1 * e := by rw [e2]; ring
    rw [abs_le]; constructor <;> linarith
  · rw [pk]
    have mr := mem (m.src (β (k + 1))) (.r i)
    rw [(FR _).2.1, if_pos (run.st k).symm] at mr
    obtain ⟨mr1, mr2⟩ := abs_le.1 mr
    obtain ⟨a, ha⟩ : ∃ a, a = m.a (β k) i := ⟨_, rfl⟩
    have a0 : 0 < a := ha ▸ f.a0 _ _
    have u1 : u (k + 1) i ≤ 1 := (run.bx _ i).2.trans (f.hi1 _ _)
    have u0 := run.nn (k + 1) i
    obtain ⟨D, hD⟩ : ∃ D, D = |x (.mem (m.src (β k)) (.r i)) - u k i * l| := ⟨_, rfl⟩
    have D0 : 0 ≤ D := hD ▸ abs_nonneg _
    have dri := dr i
    rw [← hD] at dri
    -- the error of the register
    have err : |X (.s (.mem (m.src (β (k + 1))) (.r i))) b - u (k + 1) i * X (.s (.mem (m.src (β (k + 1))) .l)) b| ≤
        A * (a * D) + 2 * (K1 * e) := by
      have k1 : |A * max 0 (m.a (β k) i * x (.mem (m.src (β k)) (.r i)) + m.c (β k) i * l) - u (k + 1) i * (A * l)| ≤ A * (a * D) := by
        have : |max 0 (m.a (β k) i * x (.mem (m.src (β k)) (.r i)) + m.c (β k) i * l) - u (k + 1) i * l| ≤ a * D := by
          refine absmax ?_ (mul_nonneg u0 l0)
          rw [run.up, hD, ← ha, ← abs_of_pos a0, ← abs_mul, abs_of_pos a0]
          exact le_of_eq (congrArg _ (by ring))
        have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ A)
        rw [← abs_of_nonneg (by linarith : 0 ≤ A), ← abs_mul, abs_of_nonneg (by linarith : 0 ≤ A)] at this
        rwa [mul_sub, show A * (u (k + 1) i * l) = u (k + 1) i * (A * l) by ring] at this
      obtain ⟨k2, k3⟩ := abs_le.1 k1
      have k4 := mul_le_mul_of_nonneg_left ml1 u0
      have k5 := mul_le_mul_of_nonneg_left ml2 u0
      have k6 : u (k + 1) i * (K1 * e) ≤ K1 * e := mul_le_of_le_one_left (by positivity) u1
      rw [abs_le]; constructor <;> linarith
    have W0 : 0 < W (k + 1) i := by linarith [run.W1 (k + 1) i]
    refine (mul_le_mul_of_nonneg_left err (mul_nonneg W0.le (by linarith))).trans ?_
    -- the old error
    have o1 : W (k + 1) i * (A * (a * D)) ≤ A * (W k i * D) := by
      have := mul_le_mul_of_nonneg_right (run.Wa k i) D0
      rw [← ha] at this
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ A); linarith
    have o2 : A * (W k i * D) * (1 / 2 + p / 4) ≤ K3 * ε * (1 - p) * L' := by
      have h1 := mul_le_mul_of_nonneg_left dri (by positivity : 0 ≤ A * (1 / 2 + p / 4))
      have h2 := mul_le_mul_of_nonneg_left G3 (mul_nonneg (by positivity : 0 ≤ K3 * ε) (by linarith : 0 ≤ 1 - p))
      have h3 : A * (W k i * D) * (1 / 2 + p / 4) * (1 / 2 + p / 2) ≤ K3 * ε * (1 - p) * L' * (1 / 2 + p / 2) := by linarith
      exact le_of_mul_le_mul_right h3 (by linarith)
    -- the new error
    have o3 : W (k + 1) i * e ≤ 2 * C * Λ * ε * p * L := by
      have h1 := mul_le_mul_of_nonneg_right (run.WC (k + 1) i) e0.le
      have h2 := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ C * Λ ^ (k + 1) * L)
      have h3 : C * Λ ^ (k + 1) * L * (2 * ε * p / Λ ^ k) = 2 * C * Λ * ε * p * L := by
        rw [pow_succ]; field_simp
      rw [he'] at h1 ⊢; linarith
    have o4 : W (k + 1) i * (1 / 2 + p / 2 / 2) * (2 * (K1 * e)) ≤ K3 * ε * (p / 2) * L' := by
      have h1 := mul_le_mul_of_nonneg_left o3 (by positivity : 0 ≤ 2 * K1)
      have h2 : W (k + 1) i * (1 / 2 + p / 2 / 2) * (2 * (K1 * e)) ≤ 2 * K1 * (W (k + 1) i * e) := by
        have : 0 ≤ 2 * K1 * (W (k + 1) i * e) := by positivity
        have := mul_le_mul_of_nonneg_left (show 1 / 2 + p / 2 / 2 ≤ 1 by linarith) this
        linarith
      have h3 := mul_le_mul_of_nonneg_left G2 (by positivity : 0 ≤ K3 * ε * (p / 2))
      have h4 : K3 * ε * (p / 2) * (2 * L) = 2 * (2 * K1 * (2 * C * Λ * ε * p * L)) := by rw [e3]; ring
      have h5 : 0 ≤ 2 * K1 * (2 * C * Λ * ε * p * L) := by positivity
      linarith
    have o5 := mul_le_mul_of_nonneg_right o1 (by linarith : 0 ≤ 1 / 2 + p / 4)
    rw [← hε]
    linarith

end Esc1

section conclusion
variable {C Λ : ℝ} {β : ℕ → Br} {u W : ℕ → Rg → ℝ} (f : Fits m A th) (run : m.Esc A C Λ β u W)

/-- The starting point `z¹`: the token of `σ₀` is `(1, u₀, 0)` and all other tokens are `0`. -/
noncomputable def AM.start (m : AM ℝ St Br Rg) (A th : ℝ) (σ : St) (u : Rg → ℝ) : Crd (Gate St Br Rg) → ℝ
  | .C1 => 1 / (m.net A th).B
  | .s j => tok j
  | .z j => ∑ i, (m.net A th).w j i * tok i
  | _ => 0
where tok : Gate St Br Rg → ℝ
  | .mem σ' .l => if σ' = σ then 1 else 0
  | .mem σ' (.r i) => if σ' = σ then u i else 0
  | _ => 0

include f run in
/-- Proposition 7.1. -/
theorem escape : ∃ ϱ0, 1 ≤ ϱ0 ∧ ∀ ϱ, ϱ0 ≤ ϱ → ∀ X Y N, Sol (m.net A th) X Y N →
    (∀ i, X i 0 = ϱ * m.start A th (m.src (β 0)) (u 0) i) → (∀ i t, 0 ≤ t → |N i t| ≤ (ϱ + t) ^ (3 / 4 : ℝ)) →
    (∀ t, 0 ≤ t → 3 ≤ X .C0 t + X .C1 t + X .C2 t) ∧
      ∀ R : ℝ, ∃ T, ∀ t, T ≤ t → R ≤ X .C0 t + X .C1 t + X .C2 t := by
  have g := f.good
  obtain ⟨Kt, kt1, HT⟩ := g.turn
  obtain ⟨K1, e1⟩ : ∃ K1, K1 = 14 * Kt * (Kt + 1) := ⟨_, rfl⟩
  obtain ⟨K4, e4⟩ : ∃ K4, K4 = K1 + 2 * ((Fintype.card St : ℝ) + 1) * K1 := ⟨_, rfl⟩
  obtain ⟨K2, e2⟩ : ∃ K2, K2 = 5 / 2 * (K4 + K1) := ⟨_, rfl⟩
  obtain ⟨K3, e3⟩ : ∃ K3, K3 = 8 * K1 * C * Λ := ⟨_, rfl⟩
  obtain ⟨d, e5⟩ : ∃ d, d = th / (2 * (Fintype.card Rg : ℝ) + 1) := ⟨_, rfl⟩
  have L0 : 0 < Λ := by linarith [run.L1]
  have C0 : 0 < C := by linarith [run.C1]
  have K10 : 0 < K1 := by rw [e1]; positivity
  have K40 : 0 < K4 := by rw [e4]; positivity
  have K20 : 0 < K2 := by rw [e2]; positivity
  have K30 : 0 < K3 := by rw [e3]; positivity
  have d0 : 0 < d := by rw [e5]; exact div_pos f.th0 (by positivity)
  have hd : (2 * Fintype.card Rg + 1) * d ≤ th := by rw [e5, mul_div_cancel₀ _ (by positivity)]
  -- the size of `ϱ`
  obtain ⟨z, z0, z1, z2, z3⟩ : ∃ z, 0 < z ∧ 2 * K1 * z ≤ d ∧ 2 * K3 * z ≤ d ∧ 8 * (K2 + K4) * z ≤ 1 := by
    refine ⟨min (d / (2 * K1)) (min (d / (2 * K3)) (1 / (8 * (K2 + K4)))), by positivity, ?_, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact min_le_left _ _
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max (6 * Kt) (1 / z ^ 4), le_max_of_le_left (by linarith), fun ϱ hϱ X Y N h hX hN => ?_⟩
  have ϱ6 : 6 * Kt ≤ ϱ := (le_max_left _ _).trans hϱ
  have ϱ1 : 1 ≤ ϱ := by linarith
  have ϱ0 : 0 < ϱ := by linarith
  have hz : hh ϱ ≤ z := hh_le ϱ0 z0 (by
    have := (le_max_right _ _).trans hϱ
    rwa [div_le_iff₀ (by positivity)] at this)
  have B0 := g.B0
  have hϱ0 := hh_pos ϱ0
  -- the first state
  have tk0 : ∀ j : Gate St Br Rg, j.lev ≠ 0 → AM.start.tok (m.src (β 0)) (u 0) j = 0 := fun j hj => by
    cases j <;> first | rfl | exact absurd rfl hj
  have tk1 : ∀ j : Gate St Br Rg, AM.start.tok (m.src (β 0)) (u 0) j ≤ 1 := fun j => by
    have h1 : ∀ i, u 0 i ≤ 1 := fun i => (run.bx 0 i).2.trans (f.hi1 (β 0) i)
    cases j with
    | mem σ y =>
      cases y with
      | l => simp only [AM.start.tok]; split_ifs <;> norm_num
      | r i => simp only [AM.start.tok]; split_ifs; exacts [h1 i, by norm_num]
      | e => simp [AM.start.tok]
    | _ => simp [AM.start.tok]
  have L0' : (m.net A th).B * X .C1 0 = ϱ := by rw [hX]; simp only [AM.start]; field_simp
  have Q2 := g.Q2
  have S0 : Esc1 m A th β u W X Kt K1 K2 K3 ϱ 0 0 ϱ := by
    have eη : 0 ≤ ϱ * hh ϱ := by positivity
    refine ⟨L0'.symm, le_rfl, by linarith, Clean.mono (τ := 0) ⟨?_, ?_, fun k => ?_, fun j hj => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩ (by positivity),
      by norm_num, ?_, ?_, fun σ hσ => ?_, ?_, fun i => ?_⟩
    · rw [hX]; simp [AM.start]
    · rw [hX]; simp [AM.start]
    · rw [hX]; simp [AM.start]
    · rw [hX]; simp only [AM.start]; rw [tk0 j hj, mul_zero]
    · unfold Sol.E; simp only [hX, AM.start]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun i _ => by ring, abs_zero]
    · rw [hX, L0']; simp only [AM.start]
      have := mul_le_mul_of_nonneg_left (tk1 j) ϱ0.le
      have := mul_le_mul_of_nonneg_right Q2 ϱ0.le
      linarith
    · rw [hX, L0']; simp only [AM.start]
      rw [Fits.sum_w]
      have : m.W A th (AM.start.tok (m.src (β 0)) (u 0)) j = 0 := by
        cases j with
        | mem σ y => rfl
        | _ => exact absurd hj (by simp [AM.net, Gate.lev])
      rw [this, mul_zero]; exact mul_nonneg (by linarith) ϱ0.le
    · rw [hX]; simp only [AM.start, mul_zero]; positivity
    · rw [hX]; simp only [AM.start, AM.start.tok, mul_zero]; positivity
    · rw [hX]; simp only [AM.start, AM.start.tok, if_neg hσ, mul_zero]; positivity
    · rw [hX]; simp only [AM.start, AM.start.tok, if_true, mul_one, sub_self, abs_zero]; positivity
    · rw [hX, hX]; simp only [AM.start, AM.start.tok, if_true]; ring_nf; simp
  -- all turns
  have ex : ∀ (k : ℕ) (x : {x : ℝ × ℝ // Esc1 m A th β u W X Kt K1 K2 K3 ϱ k x.1 x.2}),
      ∃ y : {y : ℝ × ℝ // Esc1 m A th β u W X Kt K1 K2 K3 ϱ (k + 1) y.1 y.2},
        x.1.1 + x.1.2 / 2 ≤ y.1.1 ∧ ∀ r ∈ Icc x.1.1 y.1.1, x.1.2 / Kt ≤ X .C0 r + X .C1 r + X .C2 r := fun k x => by
    obtain ⟨t', L', h1, h2, h3⟩ := x.2.step f run ϱ1 h hN kt1 (HT X Y N h) e1 e4 e2 e3 d0.le hd
      ((mul_le_mul_of_nonneg_left hz (by positivity)).trans z1) ((mul_le_mul_of_nonneg_left hz (by positivity)).trans z2)
      ((mul_le_mul_of_nonneg_left hz (by positivity)).trans z3)
    exact ⟨⟨(t', L'), h1⟩, h2, h3⟩
  choose F hF1 hF2 using ex
  let S : ∀ k : ℕ, {x : ℝ × ℝ // Esc1 m A th β u W X Kt K1 K2 K3 ϱ k x.1 x.2} := fun k =>
    Nat.rec ⟨(0, ϱ), S0⟩ (fun k x => F k x) k
  have S1 : ∀ k, S (k + 1) = F k (S k) := fun _ => rfl
  have big : ∀ k, 2 ^ k * (ϱ / 2) ≤ (S k).1.2 := fun k => ((S k).2.Lpos run ϱ1).2.2.1
  have inc : ∀ k, (S k).1.1 + ϱ / 4 ≤ (S (k + 1)).1.1 := fun k => by
    have h1 := hF1 k (S k); rw [← S1] at h1
    have h2 := ((S k).2.Lpos run ϱ1).2.1
    linarith
  have far : ∀ k : ℕ, k * (ϱ / 4) ≤ (S k).1.1 := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact (S 0).2.t0
    | succ k ih => have := inc k; push_cast; linarith
  -- each time is in a turn
  have loc : ∀ j : ℕ, ∀ t, (S j).1.1 ≤ t → ∃ k, j ≤ k ∧ t ∈ Icc (S k).1.1 (S (k + 1)).1.1 := fun j t ht => by
    have hex : ∃ i, t < (S (j + i + 1)).1.1 := by
      obtain ⟨i, hi⟩ := exists_nat_gt (t / (ϱ / 4))
      rw [div_lt_iff₀ (by positivity)] at hi
      refine ⟨i, hi.trans_le (le_trans ?_ (far (j + i + 1)))⟩
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by positivity)
    classical
    refine ⟨j + Nat.find hex, Nat.le_add_right _ _, ?_, (Nat.find_spec hex).le⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; exact ht
    · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      rw [show j + (Nat.find hex - 1) + 1 = j + Nat.find hex by omega] at this
      exact not_lt.1 this
  have bnd : ∀ k r, r ∈ Icc (S k).1.1 (S (k + 1)).1.1 → 2 ^ k * (ϱ / 2) / Kt ≤ X .C0 r + X .C1 r + X .C2 r := fun k r hr =>
    (div_le_div_of_nonneg_right (big k) (by linarith)).trans (hF2 k (S k) r (S1 k ▸ hr))
  have k0 : 0 < Kt := by linarith
  have two : ∀ k : ℕ, 2 ^ k * 3 ≤ 2 ^ k * (ϱ / 2) / Kt := fun k => by
    rw [le_div_iff₀ k0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨fun t ht => ?_, fun R => ?_⟩
  · obtain ⟨k, -, hk⟩ := loc 0 t ht
    refine le_trans ?_ ((two k).trans (bnd k t hk))
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
    refine ⟨(S j).1.1, fun t ht => ?_⟩
    obtain ⟨k, hk, hk'⟩ := loc j t ht
    refine le_trans ?_ ((two k).trans (bnd k t hk'))
    have : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have : (0 : ℝ) < 2 ^ k := by positivity
    linarith
end conclusion
end Orthant
