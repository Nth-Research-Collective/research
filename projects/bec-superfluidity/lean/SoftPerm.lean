import SoftValues

/-! Invariance of the traces under permutations of the sites. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

theorem exp_submatrix {n : Type} [Fintype n] [DecidableEq n] (e : n ≃ n) (K : Matrix n n ℂ) :
    NormedSpace.exp (K.submatrix e e) = (NormedSpace.exp K).submatrix e e := by
  let f := (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom
  have h := NormedSpace.map_exp f.toRingHom f.toLinearMap.continuous_of_finiteDimensional K
  exact h.symm

theorem trace_submatrix {n : Type} [Fintype n] (e : n ≃ n) (K : Matrix n n ℂ) :
    trace (K.submatrix e e) = trace K := Equiv.sum_comp e fun i => K i i

/-- Relabelled configurations. -/
def cperm (σ : Equiv.Perm X) (hσ : ∀ x, hard (σ x) = hard x) : Config hard ≃ Config hard where
  toFun p := ⟨fun x => p.1 (σ x), fun x hx => p.2 _ (by rw [hσ, hx])⟩
  invFun p := ⟨fun x => p.1 (σ.symm x), fun x hx => p.2 _ (by
    rw [← hσ, Equiv.apply_symm_apply, hx])⟩
  left_inv p := Subtype.ext (funext fun x => by simp)
  right_inv p := Subtype.ext (funext fun x => by simp)

variable (σ : Equiv.Perm X) (hσ : ∀ x, hard (σ x) = hard x)

theorem number_cperm (p : Config hard) : number (cperm σ hσ p) = number p := Equiv.sum_comp σ p.1

def sperm (N : ℕ) : Sector hard N ≃ Sector hard N :=
  (cperm σ hσ).subtypeEquiv fun p => by rw [number_cperm]

theorem ann_cperm (x : X) (p q : Config hard) :
    ann x (cperm σ hσ p) (cperm σ hσ q) = ann (σ x) p q := by
  unfold ann
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    funext y
    have := congrFun h (σ.symm y)
    simp only [cperm, Equiv.coe_fn_mk, Pi.add_apply, Equiv.apply_symm_apply, Pi.single_apply] at this
    rw [this, Pi.add_apply, Pi.single_apply]
    congr 1
    exact if_congr σ.symm_apply_eq rfl rfl
  · intro h
    funext y
    simp only [cperm, Equiv.coe_fn_mk, Pi.add_apply, Pi.single_apply]
    rw [h, Pi.add_apply, Pi.single_apply]
    congr 1
    exact if_congr σ.injective.eq_iff rfl rfl

theorem hop_cperm (x y : X) (p q : Config hard) :
    hop x y (cperm σ hσ p) (cperm σ hσ q) = hop (σ x) (σ y) p q := by
  unfold hop cre
  rw [← (cperm σ hσ).tsum_eq]
  exact tsum_congr fun r => by rw [ann_cperm, ann_cperm]

variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

theorem T0_cperm (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) (p q : Config hard) :
    T0 w U v β (cperm σ hσ p) (cperm σ hσ q) = T0 w U v β p q := by
  rw [T0, T0, ham_zero, ham_zero]
  congr 2
  · congr 1
    refine Eq.trans ?_ (Equiv.sum_comp σ _)
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Eq.trans ?_ (Equiv.sum_comp σ _)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hop_cperm, hw]
  · refine if_congr (cperm σ hσ).injective.eq_iff ?_ rfl
    congr 1
    unfold energy
    refine Eq.trans ?_ (Equiv.sum_comp σ _)
    exact Finset.sum_congr rfl fun x _ => by rw [hU, hv]; rfl

theorem eK_sperm (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) (N : ℕ) :
    (eK w U v β hard N).submatrix (sperm σ hσ N) (sperm σ hσ N) = eK w U v β hard N := by
  rw [eK, ← exp_submatrix]
  congr 1
  ext p q
  exact T0_cperm σ hσ hw hU hv p.1 q.1

/-- A sector trace does not change when the kernel is relabelled. -/
theorem trace_sperm (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) {S S' : Config hard → Config hard → ℂ}
    (hS : ∀ p q, S (cperm σ hσ p) (cperm σ hσ q) = S' p q) (N : ℕ) :
    trace (eK w U v β hard N * block S' N) = trace (eK w U v β hard N * block S N) := by
  have e₁ := trace_submatrix (sperm σ hσ N) (eK w U v β hard N * block S N)
  have e₂ := Matrix.submatrix_mul_equiv (eK w U v β hard N) (block S N) (sperm σ hσ N) (sperm σ hσ N)
    (sperm σ hσ N)
  have e₃ : (block S N).submatrix (sperm σ hσ N) (sperm σ hσ N) = block S' N := by
    ext p q
    exact hS p.1 q.1
  rw [eK_sperm σ hσ hw hU hv, e₃] at e₂
  rw [e₂, e₁]

theorem trace_hop_perm (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, hard (σ x) = hard x) (x y : X) (N : ℕ) :
    trace (eK w U v β hard N * block (hop (σ x) (σ y)) N) =
      trace (eK w U v β hard N * block (hop x y) N) :=
  trace_sperm σ hσ hw hU hv (fun p q => hop_cperm σ hσ x y p q) N

theorem corr_perm (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, hard (σ x) = hard x) (x y : X) :
    corr hard w U v β (σ x) (σ y) = corr hard w U v β x y := by
  have e : (∑' N, (trace (heat (hard := hard) (ham w U v (fun _ _ => 0) 0) β N *
      block (hop (σ x) (σ y)) N)).re) = ∑' N, (trace (heat (hard := hard)
        (ham w U v (fun _ _ => 0) 0) β N * block (hop x y) N)).re :=
    tsum_congr fun N => congrArg Complex.re (trace_hop_perm σ hw hU hv hσ x y N)
  rw [corr, corr, e]

end Bec.Soft

#print axioms Bec.Soft.corr_perm
