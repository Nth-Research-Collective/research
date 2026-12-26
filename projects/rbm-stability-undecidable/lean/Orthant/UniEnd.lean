import Orthant.UniA

/-! # Every `δ`-run soon enters `E_U` or `E_V`; end of Proposition 6.1 (a) -/

namespace Orthant
open Set

def USt.cls : USt → ℕ | .A => 0 | .C _ => 1 | .D => 2 | .F => 3 | .E _ => 4
/-- This number grows by at least `ι` in each round of a loop. -/
def pot : USt → (URg → ℝ) → ℝ | .A, v => 2 - v .I | .C x, v => v (.X x) | .D, v => v .I | .F, _ => 0 | .E x, v => 2 - v (.X x)

variable {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q) {w : List Bool} {N : ℕ} {β : ℕ → UBr} {u : ℕ → URg → ℝ}
  (R : Rn s q w N β u)
include hs hq R

theorem pot_step {k : ℕ} (hk : k + 1 < N) :
    ((β (k + 1)).src = (β k).src ∧ pot (β k).src (u k) + io s q ≤ pot (β k).src (u (k + 1))) ∨
      (β (k + 1)).src.cls = ((β k).src.cls + 1) % 5 := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := Rn.sz hs hq R
  cases h : (β k).src with
  | A =>
    obtain ⟨t, -, -, -, ⟨-, h2, h3, -⟩ | ⟨-, h2, -⟩⟩ := R.stepA hs hq hk h
    · exact Or.inl ⟨h2, by simp only [pot, h3]; linarith⟩
    · exact Or.inr (by rw [h2]; rfl)
  | C x =>
    obtain ⟨t, -, -, -, ⟨-, -, h2, -, h3⟩ | ⟨-, h2, -⟩⟩ := R.stepC hs hq hk h
    · exact Or.inl ⟨h2, by simp only [pot, h3, if_true]; linarith⟩
    · exact Or.inr (by rw [h2]; rfl)
  | D =>
    obtain ⟨t, -, -, -, -, ⟨-, -, h2, h3⟩ | ⟨-, h2, -⟩⟩ := R.stepD hs hq hk h
    · refine Or.inl ⟨h2, ?_⟩
      have h1 : (2 : ℝ) ≤ s := by exact_mod_cast hs
      have h4 : (1 : ℝ) ≤ kp s q := by unfold kp; push_cast; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
      have : (1 : ℝ) ≤ kp s q * s := by nlinarith
      simp only [pot, h3]; nlinarith
    · exact Or.inr (by rw [h2]; rfl)
  | F =>
    obtain ⟨t, -, -, -, -, h2, -⟩ := R.stepF hs hq hk h
    exact Or.inr (by rw [h2]; rfl)
  | E x =>
    obtain ⟨-, -, ⟨-, -, h2, -, h3⟩ | ⟨h2, -⟩⟩ := R.stepE hs hq hk h
    · exact Or.inl ⟨h2, by simp only [pot, h3]; linarith⟩
    · exact Or.inr (by rw [h2]; simp [USt.cls])

theorem pot_mem {k : ℕ} (hk : k < N) (σ : USt) : 0 ≤ pot σ (u k) ∧ pot σ (u k) ≤ 2 := by
  obtain ⟨i0, i1, -⟩ := Rn.sz hs hq R
  have a0 := R.nn k; have a1 := fun i => Rn.le1 hs hq R hk i
  cases σ with
  | A => exact ⟨by simp only [pot]; linarith [a1 .I], by simp only [pot]; linarith [a0 .I]⟩
  | C x => exact ⟨a0 _, by simp only [pot]; linarith [a1 (.X x)]⟩
  | D => exact ⟨a0 _, by simp only [pot]; linarith [a1 .I]⟩
  | F => simp [pot]
  | E x => exact ⟨by simp only [pot]; linarith [a1 (.X x)], by simp only [pot]; linarith [a0 (.X x)]⟩

/-- A loop ends soon. -/
theorem loop_end (n : ℕ) : ∀ k : ℕ, k + n < N → 2 < pot (β k).src (u k) + n * io s q →
    ∃ j, k ≤ j ∧ j < k + n ∧ (β j).src = (β k).src ∧ (β (j + 1)).src.cls = ((β k).src.cls + 1) % 5 := by
  induction n with
  | zero => intro k h1 h2; have := (pot_mem hs hq R (k := k) (by omega) (β k).src).2; norm_num at h2; linarith
  | succ n ih =>
    intro k h1 h2
    rcases pot_step hs hq R (k := k) (by omega) with ⟨h3, h4⟩ | h3
    · obtain ⟨j, j1, j2, j3, j4⟩ := ih (k + 1) (by omega) (by rw [h3]; push_cast at h2; linarith)
      exact ⟨j, by omega, by omega, j3.trans h3, by rw [j4, h3]⟩
    · exact ⟨k, le_rfl, by omega, rfl, h3⟩

theorem reach {M : ℕ} (hM : 2 < M * (io s q : ℝ)) (n : ℕ) (h : n * M < N) :
    ∃ j ≤ n * M, (β j).src.cls = ((β 0).src.cls + n) % 5 := by
  induction n with
  | zero => exact ⟨0, by simp, by have : (β 0).src.cls < 5 := by cases (β 0).src <;> simp [USt.cls]
                                  omega⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨j, j1, j2⟩ := ih (by omega)
    obtain ⟨j', j3, j4, j5, j6⟩ := loop_end hs hq R M j (by omega)
      (by linarith [(pot_mem hs hq R (k := j) (by omega) (β j).src).1])
    exact ⟨j' + 1, by rw [Nat.succ_mul]; omega, by rw [j6, j2]; omega⟩

/-- The loop at `D` keeps the form of `I`. -/
theorem loopD {f : ℝ} (f0 : 1 / 4 ≤ f) (n : ℕ) : ∀ k m : ℕ, (β k).src = .D → k + n + 1 < N → q ≤ m + 1 + n → m < q →
    u k .I = (kp s q * s * m + f) * io s q →
    ∃ j m', k ≤ j ∧ j ≤ k + n ∧ (β (j + 1)).src = .F ∧ m' < q ∧ u (j + 1) .I = (kp s q * s * m' + f) * io s q := by
  obtain ⟨h1, h2, i0, b0, -, -, ib, h3, h4⟩ := sizes hs hq
  induction n with
  | zero =>
    intro k m h1' h5 h6 h7 h8
    obtain ⟨t, -, -, -, -, ⟨-, c1, -⟩ | ⟨-, c1, c2⟩⟩ := R.stepD hs hq (k := k) (by omega) h1'
    · exfalso
      obtain rfl : q = m + 1 := by omega
      rw [h8] at c1; push_cast at c1
      have : (12 : ℝ) ≤ kp s (m + 1) * s := by nlinarith
      nlinarith
    · exact ⟨k, m, le_rfl, le_rfl, c1, h7, by rw [c2, h8]⟩
  | succ n ih =>
    intro k m h1' h5 h6 h7 h8
    obtain ⟨t, -, -, -, -, ⟨-, c1, c2, c3⟩ | ⟨-, c1, c2⟩⟩ := R.stepD hs hq (k := k) (by omega) h1'
    · have hm : m + 1 < q := by
        by_contra hm
        obtain rfl : q = m + 1 := by omega
        rw [h8] at c1; push_cast at c1
        have : (12 : ℝ) ≤ kp s (m + 1) * s := by nlinarith
        nlinarith
      obtain ⟨j, m', j1, j2, j3⟩ := ih (k + 1) (m + 1) c2 (by omega) (by omega) hm (by rw [c3, h8]; push_cast; ring)
      exact ⟨j, m', by omega, by omega, j3⟩
    · exact ⟨k, m, le_rfl, by omega, c1, h7, by rw [c2, h8]⟩

omit hs hq R in
theorem ent_exists {T : TM} (ok : T.Ok) : ∃ M : ℕ, ∀ N β u, Rn T.sy T.st T.tab N β u → M < N → ∃ k ≤ M, ∃ x p, Ent T β u k x p := by
  have hs := ok.sy2; have hq := ok.st2
  obtain ⟨-, -, i0, -⟩ := sizes hs hq
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (io T.sy T.st : ℝ))
  rw [div_lt_iff₀ i0] at hM
  refine ⟨5 * M + T.st + 3, fun N β u R h => ?_⟩
  obtain ⟨n, n4, hn⟩ : ∃ n ≤ 4, ((β 0).src.cls + n) % 5 = 1 := by
    cases (β 0).src <;> simp only [USt.cls]
    exacts [⟨1, by omega, rfl⟩, ⟨0, by omega, rfl⟩, ⟨4, by omega, rfl⟩, ⟨3, by omega, rfl⟩, ⟨2, by omega, rfl⟩]
  have nM : n * M ≤ 4 * M := Nat.mul_le_mul_right _ n4
  obtain ⟨j, j1, j2⟩ := reach hs hq R hM n (by omega)
  obtain ⟨j', j3, j4, j5, j6⟩ := loop_end hs hq R M j (by omega)
      (by linarith [(pot_mem hs hq R (k := j) (by omega) (β j).src).1])
  rw [hn] at j2
  obtain ⟨x, hx⟩ : ∃ x, (β j').src = .C x := by
    rw [j5]; cases h : (β j).src <;> rw [h] at j2 <;> simp [USt.cls] at j2 ⊢
  rw [j2] at j6
  obtain ⟨t, -, -, -, ⟨-, -, c1, -⟩ | ⟨-, c1, c2, -⟩⟩ := R.stepC hs hq (k := j') (by omega) hx
  · rw [c1] at j6; simp [USt.cls] at j6
  · obtain ⟨-, i1, -⟩ := Rn.sz hs hq R
    have I0 := R.nn j' .I; have I1 := Rn.le1 hs hq R (show j' < N by omega) .I
    obtain ⟨i, m, k1, k2, k3, k4, k5⟩ := loopD hs hq R (f := 1 / 4 + u j' .I / 2) (by linarith) T.st (j' + 1) 0 c1
      (by omega) (by omega) (by omega) (by rw [c2]; push_cast; ring)
    obtain ⟨t', -, -, g3, -, g5, g6⟩ := R.stepF hs hq (k := i + 1) (by omega) k3
    exact ⟨i + 1 + 1, by omega, _, m, g5, k4, ⟨1 / 4 + u j' .I / 2, by linarith, by linarith, by rw [g6, k5]⟩, _, R.nn _ _,
      Rn.le1 hs hq R (by omega) _, g3⟩

omit hs hq R in
/-- Proposition 6.1 (a). -/
theorem uni_a {T : TM} (ok : T.Ok) (hm : T.Mortal) : ∃ n0, ¬ (uni T.sy T.st T.tab).DRun (8 * (thU T.sy T.st : ℝ)) n0 := by
  obtain ⟨n, hn⟩ := hm.uniform ok
  obtain ⟨M, hM⟩ := ent_exists ok
  refine ⟨M + n * T.cyc + 1, fun ⟨β, u, h1, h2, h3⟩ => ?_⟩
  have e : 8 * (thU T.sy T.st : ℝ) = io T.sy T.st / 100 := by unfold thU; ring
  rw [e] at h2
  have R : Rn T.sy T.st T.tab (M + n * T.cyc + 1) β u := ⟨h1, h2, fun k hk => (h3 k hk).1, fun k hk => (h3 k hk).2⟩
  obtain ⟨k, hk, x, p, E⟩ := hM _ β u R (by omega)
  exact hn _ (cfgE_isCfg ok R E.lt _) (runs_of_ent ok R n E (by omega))

end Orthant
