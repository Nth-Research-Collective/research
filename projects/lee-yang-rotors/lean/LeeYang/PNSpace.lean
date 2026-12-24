import LeeYang.PolyCalc
import LeeYang.Generic
import LeeYang.HeatOps

/-! The space `𝒫_N` of functions, its operators, and Lemma 2.4. -/

open MvPolynomial Finset Filter Topology Module Challenge

namespace LeeYang

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

variable {m N : ℕ}

theorem pfun_eq (P : PolyS m) : pfun P = fun q => eval q (pull P) := funext fun q => (eval_pull P q).symm

theorem pfun_eq_iff {P Q : PolyS m} : pfun P = pfun Q ↔ pull (P - Q) = 0 := by
  rw [show pull (P - Q) = pull P - pull Q from map_sub _ _ _, sub_eq_zero, pfun_eq, pfun_eq]
  exact ⟨fun h => MvPolynomial.funext fun q => congrFun h q, fun h => by rw [h]⟩

theorem mem_PN {p : (Fin (m + 1) → ℂ) → ℂ} : p ∈ PN m N ↔ ∃ P : PolyS m, P.IsHomogeneous N ∧ pfun P = p := by
  have h : ∀ P : PolyS m, (LinearMap.pi fun q : Fin (m + 1) → ℂ =>
      (aeval (Challenge.Xq q) : _ →ₐ[ℂ] ℂ).toLinearMap) P = pfun P := fun P => funext fun q => by
    show aeval (Challenge.Xq q) P = _; rw [MvPolynomial.aeval_eq_eval]; rfl
  simp only [PN, Submodule.mem_map, mem_homogeneousSubmodule, h]

theorem pfun_mem {P : PolyS m} (hP : P.IsHomogeneous N) : pfun P ∈ PN m N := mem_PN.2 ⟨P, hP, rfl⟩

theorem PN_poly {p : (Fin (m + 1) → ℂ) → ℂ} (hp : p ∈ PN m N) :
    ∃ g : MvPolynomial (Fin (m + 1)) ℂ, p = fun q => eval q g := by
  obtain ⟨P, _, rfl⟩ := mem_PN.1 hp
  exact ⟨pull P, pfun_eq P⟩

theorem one_mem_PN (m N : ℕ) : (fun _ => 1) ∈ PN m N := by
  obtain ⟨w, hw⟩ := exists_one m N
  exact mem_PN.2 ⟨emb m N w, emb_homog w, by rw [pfun_eq, ← Phi_apply, hw]; simp⟩

theorem coord_mem_PN (hN : 1 ≤ N) (i : Fin (m + 1)) : (fun q => q i) ∈ PN m N := by
  obtain ⟨w, hw⟩ := exists_co m hN i
  exact mem_PN.2 ⟨emb m N w, emb_homog w, by rw [pfun_eq, ← Phi_apply, hw]; simp⟩

theorem dil_mem_PN {p : (Fin (m + 1) → ℂ) → ℂ} (hp : p ∈ PN m N) (c : ℂ) : (fun q => p (c • q)) ∈ PN m N := by
  obtain ⟨P, hP, rfl⟩ := mem_PN.1 hp
  let f : Option (Fin (m + 2)) → PolyS m := fun o => o.elim
    (C ((1 + c ^ 2) / 2) * X none + C ((1 - c ^ 2) / 2) * X (some 0))
    (Fin.cons (C ((1 - c ^ 2) / 2) * X none + C ((1 + c ^ 2) / 2) * X (some 0)) fun i => C c * X (some i.succ))
  have hl : ∀ (a : ℂ) (o : Option (Fin (m + 2))), (C a * X o : PolyS m).IsHomogeneous 1 := fun a o => by
    simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X ℂ o)
  have hf : ∀ o, (f o).IsHomogeneous 1 := by
    intro o
    cases o with
    | none => exact (hl _ _).add (hl _ _)
    | some k => exact Fin.cases ((hl _ _).add (hl _ _)) (fun i => hl _ _) k
  refine mem_PN.2 ⟨aeval f P, by simpa using hP.aeval f hf, funext fun q => ?_⟩
  show eval _ _ = eval _ _
  rw [eval_aeval_mv]
  congr 2; funext o
  have hs : ∑ i, (c • q) i ^ 2 = c ^ 2 * ∑ i, q i ^ 2 := by simp [mul_pow, mul_sum]
  cases o with
  | none =>
    simp only [f, Option.elim, map_add, map_mul, eval_C, eval_X, Challenge.Xq, Fin.cons_zero, hs]; ring
  | some k =>
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [f, Option.elim, map_add, map_mul, eval_C, eval_X, Challenge.Xq, Fin.cons_zero, hs]; ring
    · simp only [f, Option.elim, map_mul, eval_C, eval_X, Challenge.Xq, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      ring

theorem lem_2_4 : Lem_2_4 := by
  refine fun m N => ⟨⟨one_mem_PN m N, fun hN => ⟨coord_mem_PN hN, fun q => ?_⟩⟩, fun p hp c => dil_mem_PN hp c⟩
  have hd : ∀ p : PN m N, DifferentiableAt ℂ (p : (Fin (m + 1) → ℂ) → ℂ) q := by
    intro p
    obtain ⟨g, hg⟩ := PN_poly p.2
    rw [hg]; exact differentiable_eval g q
  refine ⟨{ toFun := fun p => ((p : (Fin (m + 1) → ℂ) → ℂ) q, grad (p : (Fin (m + 1) → ℂ) → ℂ) q)
            map_add' := fun p p' => Prod.ext rfl (funext fun i => ?_)
            map_smul' := fun c p => Prod.ext rfl (funext fun i => ?_) }, fun p => rfl, ?_⟩
  · simp only [grad, Submodule.coe_add, Prod.snd_add, Pi.add_apply, fderiv_add (hd p) (hd p'),
      add_apply]
  · simp only [grad, Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply, fderiv_const_smul (hd p), RingHom.id_apply,
      smul_apply]
  · rintro ⟨a, b⟩
    let p : PN m N := (a - ∑ i, b i * q i) • ⟨_, one_mem_PN m N⟩ + ∑ i, b i • ⟨_, coord_mem_PN hN i⟩
    have hp : (p : (Fin (m + 1) → ℂ) → ℂ) = fun x => eval x (C (a - ∑ i, b i * q i) + ∑ i, C (b i) * X i) := by
      funext x; simp [p]
    refine ⟨p, Prod.ext ?_ ?_⟩
    · show (p : (Fin (m + 1) → ℂ) → ℂ) q = a
      rw [hp]; simp
    · show grad (p : (Fin (m + 1) → ℂ) → ℂ) q = b
      rw [hp, grad_eval]; funext k; simp [pderiv_X, Pi.single_apply, apply_ite]

/-! ### Operators -/

/-- An operator on homogeneous polynomials that respects the null cone acts on `𝒫_N`. -/
theorem exists_PN_op (f : (PolyS m) →ₗ[ℂ] (PolyS m)) (hf : ∀ P : PolyS m, P.IsHomogeneous N → (f P).IsHomogeneous N)
    (h0 : ∀ P : PolyS m, P.IsHomogeneous N → pull P = 0 → pull (f P) = 0) :
    ∃ T : PN m N →ₗ[ℂ] PN m N, ∀ P : PolyS m, P.IsHomogeneous N → ∀ p : PN m N,
      (p : (Fin (m + 1) → ℂ) → ℂ) = pfun P → (T p : (Fin (m + 1) → ℂ) → ℂ) = pfun (f P) := by
  choose r hr hrp using fun p : PN m N => mem_PN.1 p.2
  have key : ∀ P Q : PolyS m, P.IsHomogeneous N → Q.IsHomogeneous N → pfun P = pfun Q →
      pfun (f P) = pfun (f Q) := by
    intro P Q hP hQ h
    rw [pfun_eq_iff] at h ⊢
    rw [← map_sub]; exact h0 _ (hP.sub hQ) h
  have hadd : ∀ P Q : PolyS m, pfun (P + Q) = pfun P + pfun Q := fun P Q => funext fun q => map_add _ _ _
  have hsmul : ∀ (c : ℂ) (P : PolyS m), pfun (c • P) = c • pfun P := fun c P => funext fun q => smul_eval _ _ _
  refine ⟨{ toFun := fun p => ⟨_, pfun_mem (hf _ (hr p))⟩
            map_add' := fun p p' => Subtype.ext ?_
            map_smul' := fun c p => Subtype.ext ?_ }, fun P hP p hp => key _ _ (hr p) hP ((hrp p).trans hp)⟩
  · show pfun (f (r (p + p'))) = pfun (f (r p)) + pfun (f (r p'))
    rw [← hadd, ← map_add]
    exact key _ _ (hr _) ((hr p).add (hr p')) (by rw [hrp, hadd, hrp, hrp]; rfl)
  · show pfun (f (r (c • p))) = c • pfun (f (r p))
    rw [← hsmul, ← map_smul]
    exact key _ _ (hr _) ((homogeneousSubmodule _ ℂ N).smul_mem c (hr p)) (by rw [hrp, hsmul, hrp]; rfl)

theorem exists_isLap (m N : ℕ) : ∃! Δ : PN m N →ₗ[ℂ] PN m N, IsLap Δ := by
  obtain ⟨T, hT⟩ := exists_PN_op (N := N) (lapL m) (fun P hP => by rw [lapL_apply]; exact lap_homog hP)
    (fun P hP h => by rw [lapL_apply]; exact pull_lap hP h)
  refine ⟨T, fun P hP p hp => by rw [hT P hP p hp, lapL_apply]; rfl, fun T' hT' => LinearMap.ext fun p => ?_⟩
  obtain ⟨P, hP, h⟩ := mem_PN.1 p.2
  apply Subtype.ext
  rw [hT' P hP p h.symm, hT P hP p h.symm, lapL_apply]; rfl

instance finPN (m N : ℕ) : FiniteDimensional ℂ (PN m N) := by unfold PN; infer_instance

/-! ### Coordinates on `𝒫_N` -/

variable {k : ℕ} (φ : (Fin k → ℂ) ≃ₗ[ℂ] PN m N)

/-- An operator on `𝒫_N` in coordinates. -/
noncomputable def coOp (A : PN m N →ₗ[ℂ] PN m N) : Co k →L[ℂ] Co k :=
  LinearMap.toContinuousLinearMap (φ.symm.toLinearMap ∘ₗ A ∘ₗ φ.toLinearMap)

theorem coOp_apply (A : PN m N →ₗ[ℂ] PN m N) (w : Co k) : φ (coOp φ A w) = A (φ w) := by simp [coOp]

theorem coOp_add (A B : PN m N →ₗ[ℂ] PN m N) (ε : ℝ) :
    coOp φ (A + (ε : ℂ) • B) = coOp φ A + ε • coOp φ B := by
  refine ContinuousLinearMap.ext fun w => φ.injective ?_
  rw [coOp_apply]
  show A (φ w) + (ε : ℂ) • B (φ w) = φ (coOp φ A w + ε • coOp φ B w)
  rw [map_add, coOp_apply, ← Complex.coe_smul, map_smul, coOp_apply]

theorem expo_eq (A : PN m N →ₗ[ℂ] PN m N) (t : ℝ) (w : Co k) :
    expo A t (φ w) = φ (NormedSpace.exp (t • coOp φ A) w) := by
  have hc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have hpow : ∀ j : ℕ, φ ((coOp φ A ^ j) w) = (A ^ j) (φ w) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ← ih, ← coOp_apply]; rfl
  have h := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • coOp φ A)).mapL
    (ContinuousLinearMap.apply ℂ (Co k) w)).map φ.toLinearMap.toAddMonoidHom hc
  refine HasSum.tsum_eq (h.congr_fun fun j => ?_)
  show _ = φ (((j.factorial : ℂ)⁻¹ • (t • coOp φ A) ^ j) w)
  rw [smul_pow]
  have e : (((j.factorial : ℂ)⁻¹ • (t ^ j • coOp φ A ^ j)) w) =
      ((t ^ j / (j.factorial : ℝ) : ℝ) : ℂ) • ((coOp φ A ^ j) w) := by
    show (j.factorial : ℂ)⁻¹ • ((t ^ j : ℝ) • ((coOp φ A ^ j) w)) = _
    rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  rw [e, map_smul, hpow]

/-- The elements of `𝒫_N` as polynomials in `q`, linearly in the coordinates. -/
theorem exists_rep : ∃ Φ : Co k →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ,
    ∀ w, (φ w : (Fin (m + 1) → ℂ) → ℂ) = fun q => eval q (Φ w) := by
  choose g hg using fun b : Fin k => PN_poly (φ (Pi.single b 1)).2
  refine ⟨∑ b, (LinearMap.proj b).smulRight (g b), fun w => funext fun q => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum, LinearMap.sum_apply, map_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eval]
  refine sum_congr rfl fun b _ => ?_
  have : (Pi.single b (w b) : Co k) = w b • Pi.single b 1 := by rw [← Pi.single_smul]; simp
  rw [this, map_smul, Submodule.coe_smul, Pi.smul_apply, hg b, smul_eq_mul]

theorem exists_coords (m N : ℕ) : ∃ k, Nonempty ((Fin k → ℂ) ≃ₗ[ℂ] PN m N) :=
  ⟨_, ⟨(finBasis ℂ (PN m N)).equivFun.symm⟩⟩

theorem rep_surj {Φ : Co k →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ}
    (hΦ : ∀ w, (φ w : (Fin (m + 1) → ℂ) → ℂ) = fun q => eval q (Φ w)) {g : MvPolynomial (Fin (m + 1)) ℂ}
    (hg : (fun q => eval q g) ∈ PN m N) : ∃ w, Φ w = g := by
  refine ⟨φ.symm ⟨_, hg⟩, MvPolynomial.funext fun q => ?_⟩
  have := congrFun (hΦ (φ.symm ⟨_, hg⟩)) q
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm

/-- A generator of the dilations acts as `-q·∇`. -/
theorem dil_gen {Θ : PN m N →ₗ[ℂ] PN m N} (hΘ : IsDil Θ) {Φ : Co k →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ}
    (hΦ : ∀ w, (φ w : (Fin (m + 1) → ℂ) → ℂ) = fun q => eval q (Φ w)) (w : Co k) (q : Fin (m + 1) → ℂ) :
    eval q (Φ (coOp φ Θ w)) = -D1 (Φ w) q q := by
  have h1 : HasDerivAt (fun τ : ℝ => eval q (Φ (NormedSpace.exp (τ • coOp φ Θ) w))) (eval q (Φ (coOp φ Θ w))) 0 := by
    have h := hasDerivAt_exp_apply (coOp φ Θ) w 0
    rw [zero_smul, NormedSpace.exp_zero] at h
    let l : Co k →ₗ[ℂ] ℂ := (aeval q).toLinearMap ∘ₗ Φ
    have h2 := ((LinearMap.toContinuousLinearMap l).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    have hl : ∀ x, l x = eval q (Φ x) := fun x => by
      show aeval q (Φ x) = _; rw [MvPolynomial.aeval_eq_eval]
    simp only [← hl]; exact h2
  have h2 : HasDerivAt (fun τ : ℝ => eval ((Real.exp (-τ) : ℂ) • q) (Φ w)) (-D1 (Φ w) q q) 0 := by
    have h := hasDerivAt_eval (Φ w) (fun τ : ℝ => (Real.exp (-τ) : ℂ) • q) (-q) 0 fun i => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by simpa using (hasDerivAt_neg (0 : ℝ)).exp
      simpa using h1.ofReal_comp.mul_const (q i)
    have e : -D1 (Φ w) q q = D1 (Φ w) q (-q) := by rw [← neg_one_smul ℂ q, D1_smul]; ring
    rw [e]; simpa using h
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  have h3 := hΘ τ (φ w) q
  rw [expo_eq, hΦ, hΦ] at h3
  exact h3

theorem generator : Generator := by
  intro m N
  obtain ⟨T, hT⟩ := exists_PN_op (N := N) (dilL m) (fun P hP => dilL_homog hP) (fun P hP h =>
    MvPolynomial.funext fun q => by rw [eval_dil, h]; simp [D1])
  obtain ⟨k, ⟨φ⟩⟩ := exists_coords m N
  obtain ⟨Φ, hΦ⟩ := exists_rep φ
  have hB : ∀ w q, eval q (Φ (coOp φ T w)) = -D1 (Φ w) q q := by
    intro w q
    obtain ⟨P, hP, h⟩ := mem_PN.1 (φ w).2
    have h1 := hT P hP (φ w) h.symm
    rw [← coOp_apply, hΦ, pfun_eq] at h1
    rw [hΦ, pfun_eq] at h
    have h2 : pull P = Φ w := MvPolynomial.funext fun q => congrFun h q
    rw [show eval q (Φ (coOp φ T w)) = _ from congrFun h1 q, eval_dil, h2]
  refine ⟨T, fun τ p q => ?_, fun T' hT' => LinearMap.ext fun p => ?_⟩
  · obtain ⟨w, rfl⟩ := φ.surjective p
    rw [expo_eq, hΦ, hΦ]
    exact dilation Φ _ hB τ w q
  · obtain ⟨w, rfl⟩ := φ.surjective p
    rw [← coOp_apply, ← coOp_apply]
    apply Subtype.ext
    rw [hΦ, hΦ]
    funext q
    show eval q _ = eval q _
    rw [hB, dil_gen φ hT' hΦ]

end LeeYang
