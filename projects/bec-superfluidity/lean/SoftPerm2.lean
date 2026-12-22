import SoftSector

/-! Invariance of the two-copy traces under permutations of the sites. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable (σ : Equiv.Perm X) (hσ : ∀ x, hard (σ x) = hard x)

def sperm₂ (M : ℕ) : Sector₂ hard M ≃ Sector₂ hard M :=
  ((cperm σ hσ).prodCongr (cperm σ hσ)).subtypeEquiv fun p => by
    change _ ↔ number (cperm σ hσ p.1) + number (cperm σ hσ p.2) = M
    rw [number_cperm, number_cperm]

/-- Relabelling of a two-copy matrix. -/
def rel₂ (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ →ₐ[ℂ]
    Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (sperm₂ σ hσ M).symm).toAlgHom

theorem rel₂_apply (M : ℕ) (K : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    rel₂ σ hσ M K = K.submatrix (sperm₂ σ hσ M) (sperm₂ σ hσ M) := rfl

theorem trace_rel₂ (M : ℕ) (K : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    trace (rel₂ σ hσ M K) = trace K := trace_submatrix _ K

theorem rel₂_block (M : ℕ) {S S' : Entry₂ hard}
    (h : ∀ p q : Config hard × Config hard, S (cperm σ hσ p.1, cperm σ hσ p.2)
      (cperm σ hσ q.1, cperm σ hσ q.2) = S' p q) : rel₂ σ hσ M (block₂ S M) = block₂ S' M := by
  ext p q
  exact h p.1 q.1

theorem rel₂_K2 (x y : X) (M : ℕ) :
    rel₂ σ hσ M (mat hard M M (K2 hard x y)) = mat hard M M (K2 hard (σ x) (σ y)) := by
  rw [← block₂_hop, ← block₂_hop]
  refine rel₂_block σ hσ M fun p q => ?_
  unfold double
  simp only [hop_cperm, (cperm σ hσ).injective.eq_iff]

theorem rel₂_E2 (u : X) (M : ℕ) :
    rel₂ σ hσ M (mat hard M M (E2 hard u u)) = mat hard M M (E2 hard (σ u) (σ u)) := by
  rw [← block₂_exchange, ← block₂_exchange]
  refine rel₂_block σ hσ M fun p q => ?_
  unfold exchange cre
  simp only [ann_cperm]

variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

theorem rel₂_e2 (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) (M : ℕ) : rel₂ σ hσ M (e2 w U v β hard M) = e2 w U v β hard M := by
  have h : (A2 w U v β hard M).submatrix (sperm₂ σ hσ M) (sperm₂ σ hσ M) = A2 w U v β hard M := by
    rw [← block₂_T0]
    refine (rel₂_apply σ hσ M _).symm.trans (rel₂_block σ hσ M fun p q => ?_)
    unfold double
    simp only [T0_cperm σ hσ hw hU hv, (cperm σ hσ).injective.eq_iff]
  have h₂ := exp_submatrix (sperm₂ σ hσ M) (A2 w U v β hard M)
  rw [h] at h₂
  exact h₂.symm

end Bec.Soft

#print axioms Bec.Soft.rel₂_e2
