import LeeYang.Cor15c

/-! Superadditivity of `log Z` over disjoint boxes, and the limit along boxes. -/

open Finset Filter Topology MeasureTheory Function

namespace LeeYang

universe u v

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- The partition function in a real field. -/
noncomputable def Zr (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) : ℝ :=
  ∫ s : V → Sph m, Real.exp (Er J h s) ∂(Measure.pi fun _ => sigma m)

theorem Zr_pos' (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) : 0 < Zr J h := Zr_pos J h

theorem mean_nonneg (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) {H : ℝ} (hH : 0 < H) (x : V) :
    0 ≤ gibbs J (unif m V H) fun s => co (s x) 0 := by
  have h1 := re_gform_nonneg (m := m) J hJ (fun x j => ((unif m V H x j : ℝ) : ℂ)) (fun v => by
    have := unifC_Omega (m := m) (V := V) (z := H) (by show 0 < (H : ℂ).re; simpa using hH) v
    convert this using 1
    funext j; unfold unif unifC; split_ifs <;> simp) x 0 (by simp)
  have e : (fun s : V → Sph m => gform 0 (cvec (s x))) = fun s => ((co (s x) 0 : ℝ) : ℂ) := by
    funext s; simp [gform, cvec_co]
  rw [e, exC_real, Complex.ofReal_re] at h1
  exact h1

theorem mean_perp (J : V → V → ℝ) (H : ℝ) (x : V) (i : Fin (m + 1)) :
    gibbs J (unif m V H) (fun s => co (s x) i.succ) = 0 := by
  let e : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 fun j => if j = 0 then H else 0
  let U := (refl0 m).trans (LinearIsometryEquiv.neg ℝ)
  have hU : ∀ w j, U w j = if j = 0 then w j else -w j := by
    intro w j
    show -(refl0 m w j) = _
    rw [refl0_apply]; split_ifs <;> simp
  have h1 := gibbs_iso J U (fun _ => e) (fun _ => e) (fun _ => by
    ext j; rw [hU]; by_cases hj : j = 0 <;> simp [e, hj]) (A := fun s => co (s x) i.succ) (by fun_prop)
  have h2 : ∀ s : V → Sph m, co (sphMap U (s x)) i.succ = (-1) * co (s x) i.succ := by
    intro s
    show U (s x : EuclideanSpace ℝ (Fin (m + 2))) i.succ = _
    rw [hU, if_neg (Fin.succ_ne_zero i)]; simp [co]
  simp only [h2] at h1
  have h3 := gibbs_mul J (fun (_ : V) j => e j) (-1) fun s => co (s x) i.succ
  rw [h3] at h1
  show gibbs J (fun (_ : V) j => e j) (fun s => co (s x) i.succ) = 0
  linarith

theorem gibbs_int (J : V → V → ℝ) (h : V → Fin (m + 2) → ℝ) (A : (V → Sph m) → ℝ) :
    ∫ s, A s * Real.exp (Er J h s) ∂(Measure.pi fun _ => sigma m) = gibbs J h A * Zr J h :=
  (div_mul_cancel₀ _ (Zr_pos J h).ne').symm

/-- Superadditivity for two disjoint blocks. -/
theorem Zr_sum {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (J : A ⊕ B → A ⊕ B → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (hJs : ∀ x y, J x y = J y x) {H : ℝ} (hH : 0 < H) :
    Zr (fun a a' => J (.inl a) (.inl a')) (unif m A H) * Zr (fun b b' => J (.inr b) (.inr b')) (unif m B H) ≤
      Zr J (unif m (A ⊕ B) H) := by
  set JA : A → A → ℝ := fun a a' => J (.inl a) (.inl a') with hJA
  set JB : B → B → ℝ := fun b b' => J (.inr b) (.inr b') with hJB
  let cr : (A → Sph m) × (B → Sph m) → ℝ := fun p =>
    ∑ a, ∑ b, J (.inl a) (.inr b) * ∑ j, co (p.1 a) j * co (p.2 b) j
  let gl : (A → Sph m) × (B → Sph m) → A ⊕ B → Sph m := fun p => Sum.elim p.1 p.2
  have hE : ∀ p, Er J (unif m (A ⊕ B) H) (gl p) =
      Er JA (unif m A H) p.1 + Er JB (unif m B H) p.2 + cr p := by
    intro p
    have h1 : ∑ b, ∑ a, J (.inr b) (.inl a) * ∑ j, co (p.2 b) j * co (p.1 a) j = cr p := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hJs]; congr 1; exact sum_congr rfl fun j _ => mul_comm _ _
    unfold Er
    simp only [Fintype.sum_sum_type, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, sum_add_distrib, gl,
      Sum.elim_inl, Sum.elim_inr]
    rw [h1]
    simp only [cr, hJA, hJB, unif]
    ring
  have hmp := measurePreserving_sumPiEquivProdPi_symm (ι := A) (ι' := B) (X := fun _ => Sph m) fun _ => sigma m
  have hmapeq : ∀ p, (MeasurableEquiv.sumPiEquivProdPi fun _ : A ⊕ B => ↥(Sph m)).symm p = gl p := by
    intro p; funext x; cases x <;> rfl
  have h1 : Zr J (unif m (A ⊕ B) H) = ∫ p, Real.exp (Er J (unif m (A ⊕ B) H) (gl p))
      ∂((Measure.pi fun _ : A => sigma m).prod (Measure.pi fun _ : B => sigma m)) := by
    have := hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)
      fun s => Real.exp (Er J (unif m (A ⊕ B) H) s)
    simp only [hmapeq] at this
    exact this.symm
  have cA : Continuous fun s : A → Sph m => Er JA (unif m A H) s := Er_cont _ _
  have cB : Continuous fun s : B → Sph m => Er JB (unif m B H) s := Er_cont _ _
  have ca : ∀ (a : A) j, Continuous fun p : (A → Sph m) × (B → Sph m) => co (p.1 a) j := fun a j =>
    (continuous_co a j).comp continuous_fst
  have cb : ∀ (b : B) j, Continuous fun p : (A → Sph m) × (B → Sph m) => co (p.2 b) j := fun b j =>
    (continuous_co b j).comp continuous_snd
  have ccr : Continuous cr := continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (continuous_finsetSum _ fun j _ => (ca a j).mul (cb b j))
  have cW : Continuous fun p : (A → Sph m) × (B → Sph m) =>
      Real.exp (Er JA (unif m A H) p.1) * Real.exp (Er JB (unif m B H) p.2) :=
    (Real.continuous_exp.comp (cA.comp continuous_fst)).mul (Real.continuous_exp.comp (cB.comp continuous_snd))
  have hint : ∀ {F : (A → Sph m) × (B → Sph m) → ℝ}, Continuous F →
      Integrable F ((Measure.pi fun _ : A => sigma m).prod (Measure.pi fun _ : B => sigma m)) := by
    intro F hF
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact Integrable.of_bound hF.aestronglyMeasurable K (Eventually.of_forall fun p => hK p trivial)
  -- the mean of the cross term
  have hcross : 0 ≤ ∫ p, cr p * (Real.exp (Er JA (unif m A H) p.1) * Real.exp (Er JB (unif m B H) p.2))
      ∂((Measure.pi fun _ : A => sigma m).prod (Measure.pi fun _ : B => sigma m)) := by
    have e1 : ∀ p : (A → Sph m) × (B → Sph m),
        cr p * (Real.exp (Er JA (unif m A H) p.1) * Real.exp (Er JB (unif m B H) p.2)) =
        ∑ a, ∑ b, ∑ j, J (.inl a) (.inr b) * ((co (p.1 a) j * Real.exp (Er JA (unif m A H) p.1)) *
          (co (p.2 b) j * Real.exp (Er JB (unif m B H) p.2))) := by
      intro p
      simp only [cr, sum_mul, mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
    have ci : ∀ a b j, Continuous fun p : (A → Sph m) × (B → Sph m) => J (.inl a) (.inr b) *
        ((co (p.1 a) j * Real.exp (Er JA (unif m A H) p.1)) * (co (p.2 b) j * Real.exp (Er JB (unif m B H) p.2))) :=
      fun a b j => continuous_const.mul (((ca a j).mul (Real.continuous_exp.comp (cA.comp continuous_fst))).mul
        ((cb b j).mul (Real.continuous_exp.comp (cB.comp continuous_snd))))
    simp only [e1]
    rw [integral_finsetSum _ fun a _ => hint (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun j _ => ci a b j)]
    refine sum_nonneg fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint (continuous_finsetSum _ fun j _ => ci a b j)]
    refine sum_nonneg fun b _ => ?_
    rw [integral_finsetSum _ fun j _ => hint (ci a b j)]
    refine sum_nonneg fun j _ => ?_
    rw [integral_const_mul]
    refine mul_nonneg (hJ _ _) ?_
    rw [integral_prod_mul (fun s : A → Sph m => co (s a) j * Real.exp (Er JA (unif m A H) s))
      fun s : B → Sph m => co (s b) j * Real.exp (Er JB (unif m B H) s),
      gibbs_int JA (unif m A H) fun s => co (s a) j, gibbs_int JB (unif m B H) fun s => co (s b) j]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact mul_nonneg (mul_nonneg (mean_nonneg JA (fun _ _ => hJ _ _) hH a) (Zr_pos _ _).le)
        (mul_nonneg (mean_nonneg JB (fun _ _ => hJ _ _) hH b) (Zr_pos _ _).le)
    · rw [mean_perp, zero_mul, zero_mul]
  have h2 : Zr JA (unif m A H) * Zr JB (unif m B H) =
      ∫ p, Real.exp (Er JA (unif m A H) p.1) * Real.exp (Er JB (unif m B H) p.2)
        ∂((Measure.pi fun _ : A => sigma m).prod (Measure.pi fun _ : B => sigma m)) :=
    (integral_prod_mul (fun s : A → Sph m => Real.exp (Er JA (unif m A H) s))
      fun s : B → Sph m => Real.exp (Er JB (unif m B H) s)).symm
  rw [h1, h2]
  refine (le_add_of_nonneg_right hcross).trans ?_
  rw [← integral_add (hint cW) (hint (F := fun p => cr p * (Real.exp (Er JA (unif m A H) p.1) *
    Real.exp (Er JB (unif m B H) p.2))) (ccr.mul cW))]
  refine integral_mono (hint (cW.add (ccr.mul cW))) (hint ?_) fun p => ?_
  · simp only [hE]
    exact Real.continuous_exp.comp (((cA.comp continuous_fst).add (cB.comp continuous_snd)).add ccr)
  · show Real.exp (Er JA (unif m A H) p.1) * Real.exp (Er JB (unif m B H) p.2) +
      cr p * (Real.exp (Er JA (unif m A H) p.1) * Real.exp (Er JB (unif m B H) p.2)) ≤
        Real.exp (Er J (unif m (A ⊕ B) H) (gl p))
    rw [hE, Real.exp_add, Real.exp_add]
    have h3 := Real.add_one_le_exp (cr p)
    have h4 : 0 < Real.exp (Er JA (unif m A H) p.1) * Real.exp (Er JB (unif m B H) p.2) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]

/-- Relabelling of the sites. -/
theorem Zr_equiv {W : Type v} [Fintype W] [DecidableEq W] (e : V ≃ W) (J : W → W → ℝ)
    (h : W → Fin (m + 2) → ℝ) : Zr (fun x y => J (e x) (e y)) (fun x => h (e x)) = Zr J h := by
  have hmp := measurePreserving_piCongrLeft (α := fun _ : W => Sph m) (fun _ => sigma m) e
  have h1 := hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) fun s => Real.exp (Er J h s)
  have h2 : ∀ s : V → Sph m, Er J h (MeasurableEquiv.piCongrLeft (fun _ : W => ↥(Sph m)) e s) =
      Er (fun x y => J (e x) (e y)) (fun x => h (e x)) s := by
    intro s
    have h3 : ∀ x, (MeasurableEquiv.piCongrLeft (fun _ : W => ↥(Sph m)) e s) (e x) = s x := fun x =>
      Equiv.piCongrLeft_apply_apply (fun _ : W => ↥(Sph m)) e s x
    unfold Er
    rw [← e.sum_comp, ← e.sum_comp fun x => ∑ j, h x j * _]
    simp only [← e.sum_comp fun y => (if _ = y then (0 : ℝ) else _), h3, e.apply_eq_iff_eq]
  simp only [h2] at h1
  exact h1

/-! ### The lattice -/

variable {ν : ℕ}

/-- The couplings `J(x - y)` between the sites of a finite set `A ⊂ ℤ^ν`. -/
def JA (J : (Fin ν → ℤ) → ℝ) (A : Finset (Fin ν → ℤ)) : A → A → ℝ := fun x y => J (x.1 - y.1)

/-- `log Z_A` in the field `H e₁`. -/
noncomputable def P (m : ℕ) (J : (Fin ν → ℤ) → ℝ) (H : ℝ) (A : Finset (Fin ν → ℤ)) : ℝ :=
  Real.log (Zr (JA J A) (unif m A H))

/-- The lbox with lower corner `a` and side lengths `N`. -/
noncomputable def lbox (a : Fin ν → ℤ) (N : Fin ν → ℕ) : Finset (Fin ν → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (a i) (a i + N i)

theorem mem_lbox {a x : Fin ν → ℤ} {N : Fin ν → ℕ} : x ∈ lbox a N ↔ ∀ i, a i ≤ x i ∧ x i < a i + N i := by
  simp [lbox, Fintype.mem_piFinset]

theorem card_lbox (a : Fin ν → ℤ) (N : Fin ν → ℕ) : (lbox a N).card = ∏ i, N i := by
  simp [lbox, Fintype.card_piFinset]

theorem Zr_lbox (J : (Fin ν → ℤ) → ℝ) (H : ℝ) (a : Fin ν → ℤ) (N : Fin ν → ℕ) :
    Zr (JA J (lbox a N)) (unif m _ H) = Zr (JA J (lbox 0 N)) (unif m _ H) := by
  let e : (lbox 0 N) ≃ (lbox a N) :=
    { toFun := fun x => ⟨x.1 + a, mem_lbox.2 fun i => by
        have := mem_lbox.1 x.2 i; simp at this ⊢; omega⟩
      invFun := fun x => ⟨x.1 - a, mem_lbox.2 fun i => by
        have := mem_lbox.1 x.2 i; simp at this ⊢; omega⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  rw [← Zr_equiv e]
  congr 1
  funext x y
  show J ((x.1 + a) - (y.1 + a)) = J (x.1 - y.1)
  rw [add_sub_add_right_eq_sub]

variable {J : (Fin ν → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) (hJs : ∀ x, J (-x) = J x) {H : ℝ} (hH : 0 < H)

include hJ hJs hH

theorem P_union {A B : Finset (Fin ν → ℤ)} (h : Disjoint A B) : P m J H A + P m J H B ≤ P m J H (A ∪ B) := by
  unfold P
  rw [← Real.log_mul (Zr_pos' _ _).ne' (Zr_pos' _ _).ne']
  refine Real.log_le_log (mul_pos (Zr_pos' _ _) (Zr_pos' _ _)) ?_
  have h1 := Zr_sum (m := m) (fun x y : A ⊕ B => JA J (A ∪ B) (Equiv.Finset.union A B h x) (Equiv.Finset.union A B h y))
    (fun _ _ => hJ _) (fun x y => by unfold JA; rw [← hJs, neg_sub]) hH
  rw [← Zr_equiv (Equiv.Finset.union A B h)]
  exact h1

theorem P_nonneg (A : Finset (Fin ν → ℤ)) : 0 ≤ P m J H A := by
  induction A using Finset.induction_on with
  | empty => unfold P Zr Er; simp
  | insert x A hx ih =>
    have h1 := P_union (m := m) hJ hJs hH (disjoint_singleton_left.2 hx)
    rw [← insert_eq] at h1
    refine le_trans ?_ h1
    refine add_nonneg ?_ ih
    unfold P
    refine Real.log_nonneg ?_
    unfold Zr
    let x₀ : ({x} : Finset (Fin ν → ℤ)) := ⟨x, mem_singleton_self x⟩
    have hE : ∀ s : ({x} : Finset (Fin ν → ℤ)) → Sph m, Er (JA J {x}) (unif m _ H) s = H * co (s x₀) 0 := by
      intro s
      have h2 : ∀ y : ({x} : Finset (Fin ν → ℤ)), y = x₀ := fun y => Subtype.ext (mem_singleton.1 y.2)
      have h3 : (univ : Finset ({x} : Finset (Fin ν → ℤ))) = {x₀} := by
        ext y; exact iff_of_true (mem_univ _) (mem_singleton.2 (h2 y))
      unfold Er
      rw [h3]; simp [unif]
    simp only [hE]
    have h3 : ∫ s : ({x} : Finset (Fin ν → ℤ)) → Sph m, Real.exp (H * co (s x₀) 0) ∂(Measure.pi fun _ => sigma m) =
        ∫ t, Real.exp (H * co t 0) ∂(sigma m) :=
      integral_comp_eval (μ := fun _ : ({x} : Finset (Fin ν → ℤ)) => sigma m) (i := x₀)
        (f := fun t => Real.exp (H * co t 0)) (Continuous.aestronglyMeasurable (by fun_prop))
    rw [h3]
    have h4 : ∫ t : Sph m, (1 + H * co t 0) ∂(sigma m) = 1 := by
      rw [integral_add (integrable_const _) (sph_int (by fun_prop)), integral_const_mul]
      have : ∫ t : Sph m, co t 0 ∂(sigma m) = 0 := by
        refine sph_odd (by fun_prop) fun s => ?_
        rfl
      rw [this]; simp
    rw [← h4]
    exact integral_mono (sph_int (by fun_prop)) (sph_int (by fun_prop)) fun t => by
      have := Real.add_one_le_exp (H * co t 0); show 1 + H * co t 0 ≤ _; linarith

theorem P_mono {A B : Finset (Fin ν → ℤ)} (h : A ⊆ B) : P m J H A ≤ P m J H B := by
  have h1 := P_union (m := m) hJ hJs hH (disjoint_sdiff (s := A) (t := B))
  rw [union_sdiff_of_subset h] at h1
  have := P_nonneg (m := m) hJ hJs hH (B \ A)
  linarith

theorem P_biUnion {κ : Type*} [DecidableEq κ] (t : Finset κ) (A : κ → Finset (Fin ν → ℤ))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) : ∑ i ∈ t, P m J H (A i) ≤ P m J H (t.biUnion A) := by
  induction t using Finset.induction_on with
  | empty => simpa using P_nonneg (m := m) hJ hJs hH ∅
  | insert i t hi ih =>
    rw [sum_insert hi, biUnion_insert]
    refine le_trans (by linarith) (P_union hJ hJs hH ?_)
    rw [disjoint_biUnion_right]
    exact fun j hj => hd i j fun h => hi (h ▸ hj)

theorem P_tile (k N : Fin ν → ℕ) (hk : ∀ i, 0 < k i) :
    (∏ i, ((N i / k i : ℕ) : ℝ)) * P m J H (lbox 0 k) ≤ P m J H (lbox 0 N) := by
  let t : Finset (Fin ν → ℕ) := Fintype.piFinset fun i => range (N i / k i)
  let A : (Fin ν → ℕ) → Finset (Fin ν → ℤ) := fun q => lbox (fun i => (k i : ℤ) * q i) k
  have h1 := P_biUnion (m := m) hJ hJs hH t A (by
    intro q q' hqq
    rw [disjoint_left]
    intro x hx hx'
    refine hqq (funext fun i => ?_)
    have h2 := mem_lbox.1 hx i; have h3 := mem_lbox.1 hx' i
    have hki : (0 : ℤ) < k i := by exact_mod_cast hk i
    have h4 : (q i : ℤ) < q' i + 1 := lt_of_mul_lt_mul_left (by linarith [h2.1, h3.2]) hki.le
    have h5 : (q' i : ℤ) < q i + 1 := lt_of_mul_lt_mul_left (by linarith [h3.1, h2.2]) hki.le
    omega)
  have h2 : ∀ q, P m J H (A q) = P m J H (lbox 0 k) := fun q => by unfold P; rw [Zr_lbox]
  simp only [h2, sum_const, nsmul_eq_mul] at h1
  have h3 : ((t.card : ℕ) : ℝ) = ∏ i, ((N i / k i : ℕ) : ℝ) := by
    simp [t, Fintype.card_piFinset]
  rw [h3] at h1
  refine h1.trans (P_mono hJ hJs hH ?_)
  intro x hx
  obtain ⟨q, hq, hx⟩ := mem_biUnion.1 hx
  refine mem_lbox.2 fun i => ?_
  have h4 := mem_lbox.1 hx i
  have h5 : q i < N i / k i := mem_range.1 (Fintype.mem_piFinset.1 hq i)
  have h6 : k i * (q i + 1) ≤ N i := (Nat.mul_le_mul_left _ h5).trans (Nat.mul_div_le _ _)
  have h7 : (k i : ℤ) * (q i + 1) ≤ N i := by exact_mod_cast h6
  have h8 : (0 : ℤ) ≤ (k i : ℤ) * q i := by positivity
  simp only [Pi.zero_apply]
  constructor <;> linarith [h4.1, h4.2]

/-- The limit along boxes. -/
theorem P_limit {B : ℝ} (hB : ∀ A : Finset (Fin ν → ℤ), P m J H A ≤ A.card * B) :
    ∃ c, Tendsto (fun N : Fin ν → ℕ => P m J H (lbox 0 N) / (lbox 0 N).card)
      (Filter.pi fun _ : Fin ν => atTop) (𝓝 c) := by
  let R : (Fin ν → ℕ) → ℝ := fun N => P m J H (lbox 0 N) / (lbox 0 N).card
  let S : Set ℝ := R '' {k | ∀ i, 0 < k i}
  have hc : ∀ N : Fin ν → ℕ, (∀ i, 0 < N i) → (0 : ℝ) < (lbox 0 N).card := by
    intro N hN; rw [card_lbox]; exact_mod_cast prod_pos fun i _ => hN i
  have hbdd : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    show P m J H (lbox 0 k) / _ ≤ B
    rw [div_le_iff₀ (hc k hk), mul_comm]; exact hB _
  have hne : S.Nonempty := ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩
  have hev : ∀ᶠ N : Fin ν → ℕ in Filter.pi fun _ : Fin ν => atTop, ∀ i, 0 < N i := by
    rw [eventually_all]
    exact fun i => (tendsto_eval_pi (fun _ : Fin ν => (atTop : Filter ℕ)) i).eventually (eventually_gt_atTop 0)
  refine ⟨sSup S, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨_, ⟨k, hk, rfl⟩, hak⟩ := exists_lt_of_lt_csSup hne ha
    have hlim : Tendsto (fun N : Fin ν → ℕ => (∏ i, (((N i / k i : ℕ) : ℝ) / N i)) * P m J H (lbox 0 k))
        (Filter.pi fun _ : Fin ν => atTop) (𝓝 ((∏ i, (1 / (k i : ℝ))) * P m J H (lbox 0 k))) := by
      refine Tendsto.mul_const _ (tendsto_finsetProd _ fun i _ => ?_)
      have h1 : Tendsto (fun n : ℕ => ((n / k i : ℕ) : ℝ) / n) atTop (𝓝 (1 / (k i : ℝ))) := by
        have hki : (0 : ℝ) < k i := by exact_mod_cast hk i
        have h2 : Tendsto (fun n : ℕ => 1 / (k i : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (k i : ℝ))) := by
          simpa using tendsto_one_div_atTop_nhds_zero_nat.const_sub (1 / (k i : ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          have h3 : (n : ℝ) < k i * ((n / k i : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n (hk i)
          rw [le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne', one_div, sub_le_iff_le_add,
            inv_mul_le_iff₀ hki]
          exact h3.le
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_le_iff₀ hn', one_div, ← div_eq_inv_mul]
          exact Nat.cast_div_le
      exact h1.comp (tendsto_eval_pi (fun _ : Fin ν => (atTop : Filter ℕ)) i)
    have hRk : R k = (∏ i, (1 / (k i : ℝ))) * P m J H (lbox 0 k) := by
      show P m J H (lbox 0 k) / _ = _
      rw [card_lbox]; simp only [one_div, prod_inv_distrib]; push_cast; field_simp
    rw [← hRk] at hlim
    filter_upwards [hlim.eventually_const_lt hak, hev] with N hN hN0
    refine hN.trans_le ?_
    show _ ≤ P m J H (lbox 0 N) / _
    rw [le_div_iff₀ (hc N hN0)]
    refine le_trans (le_of_eq ?_) (P_tile hJ hJs hH k N hk)
    rw [card_lbox, prod_div_distrib]
    have : (∏ i, (N i : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (hN0 i).ne'
    push_cast; field_simp
  · filter_upwards [hev] with N hN
    exact (le_csSup hbdd ⟨N, hN, rfl⟩).trans_lt ha

end LeeYang
