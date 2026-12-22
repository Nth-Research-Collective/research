import LeeYang.HeatOps

/-! Decomposition of homogeneous polynomials into eigenvectors of `lap`. -/

open MvPolynomial Finset Filter Topology Module

set_option linter.unusedSimpArgs false

namespace LeeYang

variable {m : ℕ}

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

/-- The weight that counts the degree in `X₁, …, X_D`. -/
def xw (m : ℕ) : Option (Fin (m + 2)) → ℕ := fun o => o.elim 0 fun _ => 1

/-- The eigenvalue `l (l + D - 2)`. -/
noncomputable def ev (m l : ℕ) : ℂ := (l : ℂ) * (l + m)

theorem ev_ne {m k l : ℕ} (h : l < k) : ev m k - ev m l ≠ 0 := by
  have : ev m k - ev m l = (((k : ℝ) - l) * (k + l + m) : ℝ) := by
    simp only [ev]; push_cast; ring
  rw [this]
  have h1 : (l : ℝ) < k := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h4 : ((k : ℝ) - l) * (k + l + m) ≠ 0 := (mul_pos (sub_pos.2 h1) (by linarith)).ne'
  exact Complex.ofReal_ne_zero.2 h4

/-- Homogeneous polynomials of degree `N` that are eigenvectors for `-l (l + D - 2)`. -/
noncomputable def Eig (m N l : ℕ) : Submodule ℂ (PolyS m) :=
  homogeneousSubmodule _ ℂ N ⊓ LinearMap.ker (lapL m + ev m l • LinearMap.id)

theorem mem_Eig {N l : ℕ} {P : PolyS m} :
    P ∈ Eig m N l ↔ P.IsHomogeneous N ∧ lap P = -(ev m l • P) := by
  simp only [Eig, Submodule.mem_inf, mem_homogeneousSubmodule, LinearMap.mem_ker,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, lapL_apply]
  rw [add_eq_zero_iff_eq_neg]

/-- Sum of the eigenspaces with `2 ≤ l < k`. -/
noncomputable def High (m N k : ℕ) : Submodule ℂ (PolyS m) :=
  ⨆ l : {l : ℕ // 2 ≤ l ∧ l < k}, Eig m N l

/-- The linear functions `X₀^{N-1} a·X`. -/
noncomputable def linP (m N : ℕ) (a : Fin (m + 2) → ℂ) : PolyS m :=
  X none ^ (N - 1) * ∑ j, C (a j) * X (some j)

theorem euler_xhom {P : PolyS m} {k : ℕ} (hP : P.IsWeightedHomogeneous (xw m) k) :
    euler P = (k : ℂ) • P := by
  have h := hP.sum_weight_X_mul_pderiv
  rw [Fintype.sum_option] at h
  simp only [xw, Option.elim, zero_smul, one_smul, zero_add] at h
  rw [euler, h, ← Nat.cast_smul_eq_nsmul ℂ]

theorem lapx_xhom {P : PolyS m} {k N : ℕ} (hP : P.IsWeightedHomogeneous (xw m) k)
    (hN : P.IsHomogeneous N) :
    lap P + ev m k • P = X none ^ 2 * ∑ j : Fin (m + 2), pderiv (some j) (pderiv (some j) P) := by
  rw [lap, euler_xhom hP]
  have : euler ((k : ℂ) • P) = (k : ℂ) • ((k : ℂ) • P) := by
    rw [← eulerL_apply, map_smul, eulerL_apply, euler_xhom hP]
  rw [this, ev]; module

/-- `lap + λ_k` is onto on the sum of the lower eigenspaces. -/
theorem high_resolvent {N k : ℕ} {R : PolyS m} (hR : R ∈ High m N k) :
    ∃ R' ∈ High m N k, lap R' + ev m k • R' = R := by
  have hle : High m N k ≤ (High m N k).map (lapL m + ev m k • LinearMap.id) := by
    refine iSup_le fun l => ?_
    intro P hP
    refine ⟨(ev m k - ev m l)⁻¹ • P, Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem (p := fun l : {l : ℕ // 2 ≤ l ∧ l < k} => Eig m N l) l hP), ?_⟩
    have h1 := (mem_Eig.1 hP).2
    have h2 := ev_ne (m := m) l.2.2
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      lapL_apply, h1]
    rw [show -(ev m l • P) + ev m k • P = (ev m k - ev m l) • P by module, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  obtain ⟨R', h1, h2⟩ := hle hR
  exact ⟨R', h1, by simpa [lapL_apply] using h2⟩

theorem high_mono {N k k' : ℕ} (h : k ≤ k') : High m N k ≤ High m N k' :=
  iSup_le fun l => le_iSup_of_le (⟨l, l.2.1, l.2.2.trans_le h⟩ : {l : ℕ // 2 ≤ l ∧ l < k'}) le_rfl

theorem X0_homog (m N : ℕ) : (X none ^ N : PolyS m).IsHomogeneous N := by
  simpa using (isHomogeneous_X ℂ (none : Option (Fin (m + 2)))).pow N

theorem linP_homog {N : ℕ} (hN : 0 < N) (a : Fin (m + 2) → ℂ) : (linP m N a).IsHomogeneous N := by
  have h1 : (∑ j, C (a j) * X (some j) : PolyS m).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X ℂ (some j))
  have := (X0_homog m (N - 1)).mul h1
  rwa [Nat.sub_add_cancel hN] at this

theorem pderiv_X0_pow (N : ℕ) (j : Fin (m + 2)) (Q : PolyS m) :
    pderiv (some j) (X none ^ N * Q) = X none ^ N * pderiv (some j) Q := by
  rw [Derivation.leibniz, pderiv_pow, pderiv_X_of_ne (by simp)]; simp

theorem lap_X0 (N : ℕ) : lap (X none ^ N : PolyS m) = 0 := by
  have h : ∀ j : Fin (m + 2), pderiv (some j) (X none ^ N : PolyS m) = 0 := by
    intro j; rw [pderiv_pow, pderiv_X_of_ne (by simp)]; simp
  simp [lap, euler, h]

theorem lap_linP (N : ℕ) (a : Fin (m + 2) → ℂ) : lap (linP m N a) = -(ev m 1 • linP m N a) := by
  classical
  have h1 : ∀ j : Fin (m + 2), pderiv (some j) (linP m N a) = X none ^ (N - 1) * C (a j) := by
    intro j
    rw [linP, pderiv_X0_pow, map_sum, sum_eq_single j]
    · rw [pderiv_C_mul, pderiv_X_self]; simp [smul_eq_C_mul]
    · intro i _ hij; rw [pderiv_C_mul, pderiv_X_of_ne (by simpa using hij)]; simp
    · simp
  have h2 : euler (linP m N a) = linP m N a := by
    simp only [euler, h1]; rw [linP, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h3 : ∀ j : Fin (m + 2), pderiv (some j) (pderiv (some j) (linP m N a)) = 0 := by
    intro j; rw [h1, pderiv_X0_pow, pderiv_C, mul_zero]
  rw [lap, h2, h2]; simp only [h3, sum_const_zero, mul_zero, ev]
  push_cast; module

theorem xhom_zero {P : PolyS m} {N : ℕ} (h : P.IsWeightedHomogeneous (xw m) 0)
    (hN : P.IsHomogeneous N) : ∃ c : ℂ, P = c • X none ^ N := by
  classical
  refine ⟨coeff (Finsupp.single none N) P, ?_⟩
  ext d
  rw [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · rw [hd]
  · by_contra hc
    apply hd
    have h1 := h hc
    have h2 := hN hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option] at h1 h2
    simp only [xw, Option.elim, smul_eq_mul, mul_zero, mul_one, zero_add, Pi.one_apply] at h1 h2
    rw [h1, add_zero] at h2
    ext o
    cases o with
    | none => simp [h2]
    | some j => simp [(sum_eq_zero_iff.1 h1) j (mem_univ _)]

theorem xhom_pderiv {P : PolyS m} {k : ℕ} (h : P.IsWeightedHomogeneous (xw m) (k + 1))
    (j : Fin (m + 2)) : (pderiv (some j) P).IsWeightedHomogeneous (xw m) k :=
  h.pderiv (by simp [xw])

theorem xhom_one {P : PolyS m} {N : ℕ} (h : P.IsWeightedHomogeneous (xw m) 1)
    (hN : P.IsHomogeneous N) : ∃ a, P = linP m N a := by
  have h1 : ∀ j : Fin (m + 2), ∃ c : ℂ, pderiv (some j) P = c • X none ^ (N - 1) := fun j =>
    xhom_zero (xhom_pderiv (k := 0) h j) hN.pderiv
  choose a ha using h1
  refine ⟨a, ?_⟩
  have h2 := euler_xhom h
  rw [Nat.cast_one, one_smul] at h2
  rw [← h2, euler, linP, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ha, smul_eq_C_mul]; ring

theorem decomp_xhom {N : ℕ} (h0 : 0 < N) (k : ℕ) : ∀ P : PolyS m, P.IsWeightedHomogeneous (xw m) k →
    P.IsHomogeneous N → ∃ (c : ℂ) (a : Fin (m + 2) → ℂ), ∃ Z ∈ High m N (k + 1),
      P = c • X none ^ N + linP m N a + Z := by
  have lin0 : linP m N 0 = 0 := by simp [linP]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hP hN
    match k, ih, hP with
    | 0, _, hP =>
      obtain ⟨c, hc⟩ := xhom_zero hP hN
      exact ⟨c, 0, 0, Submodule.zero_mem _, by rw [lin0, ← hc]; simp⟩
    | 1, _, hP =>
      obtain ⟨a, ha⟩ := xhom_one hP hN
      exact ⟨0, a, 0, Submodule.zero_mem _, by rw [← ha]; simp⟩
    | k + 2, ih, hP =>
      obtain ⟨R, hR⟩ : ∃ R : PolyS m, R = X none ^ 2 * ∑ j : Fin (m + 2), pderiv (some j) (pderiv (some j) P) := ⟨_, rfl⟩
      have hRl := lapx_xhom hP hN
      rw [← hR] at hRl
      have hRN : R.IsHomogeneous N := by
        rw [← hRl]; refine (lap_homog hN).add ?_
        rw [smul_eq_C_mul]; simpa using (isHomogeneous_C _ (ev m (k + 2))).mul hN
      have hRx : R.IsWeightedHomogeneous (xw m) k := by
        have h1 : (X none ^ 2 : PolyS m).IsWeightedHomogeneous (xw m) 0 := by
          have := (isWeightedHomogeneous_X ℂ (xw m) none).pow 2
          simpa [xw] using this
        rw [hR]
        have h2 := h1.mul (IsWeightedHomogeneous.sum univ _ k fun j _ =>
          xhom_pderiv (xhom_pderiv (k := k + 1) hP j) j)
        rwa [zero_add] at h2
      obtain ⟨c, a, Z, hZ, hdec⟩ := ih k (by omega) R hRx hRN
      obtain ⟨Z', hZ', hres⟩ := high_resolvent
        (high_mono (m := m) (N := N) (show k + 1 ≤ k + 2 by omega) hZ)
      have e0 : ev m (k + 2) ≠ 0 := by
        have := ev_ne (m := m) (show 0 < k + 2 by omega); simpa [ev] using this
      have e1 : ev m (k + 2) - ev m 1 ≠ 0 := ev_ne (by omega)
      set c' := (ev m (k + 2))⁻¹ * c
      set a' := (ev m (k + 2) - ev m 1)⁻¹ • a with ha'
      have hlin : ∀ (z : ℂ) (b : Fin (m + 2) → ℂ), linP m N (z • b) = z • linP m N b := by
        intro z b
        simp only [linP, Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc, ← mul_sum]
        ring
      set T := P - (c' • X none ^ N + linP m N a' + Z') with hT
      have hZN : Z'.IsHomogeneous N := by
        have : High m N (k + 2) ≤ homogeneousSubmodule _ ℂ N := iSup_le fun l => inf_le_left
        exact this hZ'
      have hlinN : (linP m N a').IsHomogeneous N := linP_homog h0 _
      have hTE : T ∈ Eig m N (k + 2) := by
        refine mem_Eig.2 ⟨?_, ?_⟩
        · refine hN.sub (((?_ : IsHomogeneous _ _).add hlinN).add hZN)
          rw [smul_eq_C_mul]; simpa using (isHomogeneous_C _ c').mul (X0_homog m N)
        · have h3 : lap P = R - ev m (k + 2) • P := by rw [← hRl]; abel
          have h4 : lap Z' = Z - ev m (k + 2) • Z' := by rw [← hres]; abel
          have h5 : lap T = lap P - (c' • lap (X none ^ N) + lap (linP m N a') + lap Z') := by
            simp only [← lapL_apply, hT, map_sub, map_add, map_smul]
          rw [h5, lap_X0, lap_linP, h3, h4, hdec, hT, ha', hlin]
          have h6 : c = ev m (k + 2) * c' := by simp only [c']; field_simp
          have h7 : linP m N a = ((ev m (k + 2) - ev m 1) * (ev m (k + 2) - ev m 1)⁻¹) •
              linP m N a := by rw [mul_inv_cancel₀ e1, one_smul]
          rw [h6]
          nth_rewrite 1 [h7]
          module
      refine ⟨c', a', Z' + T, Submodule.add_mem _ (high_mono (by omega) hZ')
        (Submodule.mem_iSup_of_mem (p := fun l : {l : ℕ // 2 ≤ l ∧ l < k + 2 + 1} => Eig m N l)
          ⟨k + 2, by omega, by omega⟩ hTE), ?_⟩
      rw [hT]; abel

/-- Every homogeneous polynomial is `c X₀^N + X₀^{N-1} a·X` plus eigenvectors with `l ≥ 2`. -/
theorem decomp {N : ℕ} (h0 : 0 < N) {P : PolyS m} (hP : P.IsHomogeneous N) :
    ∃ (c : ℂ) (a : Fin (m + 2) → ℂ) (k : ℕ), ∃ Z ∈ High m N k,
      P = c • X none ^ N + linP m N a + Z := by
  classical
  let G : (PolyS m) → Prop := fun P => ∃ (c : ℂ) (a : Fin (m + 2) → ℂ) (k : ℕ), ∃ Z ∈ High m N k,
      P = c • X none ^ N + linP m N a + Z
  have hadd : ∀ a b : Fin (m + 2) → ℂ, linP m N (a + b) = linP m N a + linP m N b := by
    intro a b
    simp only [linP, Pi.add_apply, C_add, add_mul, sum_add_distrib, mul_add]
  have hG : ∀ s : Finset (Option (Fin (m + 2)) →₀ ℕ), s ⊆ P.support →
      G (∑ d ∈ s, monomial d (coeff d P)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, 0, 0, 0, Submodule.zero_mem _, by simp [linP]⟩
    | insert d s hd ih =>
      intro hs
      obtain ⟨c, a, k, Z, hZ, h1⟩ := ih ((subset_insert _ _).trans hs)
      have hd1 := hP (mem_support_iff.1 (hs (mem_insert_self _ _)))
      obtain ⟨c', a', Z', hZ', h2⟩ := decomp_xhom (m := m) h0 (Finsupp.weight (xw m) d)
        (monomial d (coeff d P)) (isWeightedHomogeneous_monomial _ _ _ rfl)
        (isWeightedHomogeneous_monomial _ _ _ hd1)
      refine ⟨c' + c, a' + a, max (Finsupp.weight (xw m) d + 1) k, Z' + Z,
        Submodule.add_mem _ (high_mono (le_max_left _ _) hZ') (high_mono (le_max_right _ _) hZ), ?_⟩
      rw [sum_insert hd, h1, h2, hadd]; module
  have := hG _ (Subset.refl _)
  rwa [← P.as_sum] at this

end LeeYang
