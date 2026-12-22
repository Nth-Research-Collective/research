import SoftCopy

/-! Sums over all sectors of products of one-copy weights. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

/-! ### Sums over pairs in one fibre -/

section Fibre

variable {A : Type} (ν : A → ℕ) [∀ N, Fintype {a // ν a = N}]

def pairMap : (Σ N, {a // ν a = N} × {a // ν a = N}) → A × A := fun z => (z.2.1.1, z.2.2.1)

omit [∀ N, Fintype {a // ν a = N}] in
theorem pairMap_injective : Function.Injective (pairMap ν) := by
  rintro ⟨N, ⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨N', ⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  change a = a' at h₁
  change b = b' at h₂
  subst h₁ h₂ ha
  subst ha'
  rfl

omit [∀ N, Fintype {a // ν a = N}] in
theorem pairMap_range {z : A × A} (h : ν z.1 = ν z.2) : z ∈ Set.range (pairMap ν) :=
  ⟨⟨ν z.2, ⟨z.1, h⟩, ⟨z.2, rfl⟩⟩, rfl⟩

variable {ν}

theorem fibre_summable {G : A × A → ℂ} (h0 : ∀ z, G z ≠ 0 → ν z.1 = ν z.2)
    (hs : Summable fun N => ∑ p : {a // ν a = N}, ∑ q : {a // ν a = N}, ‖G (p.1, q.1)‖) :
    Summable fun z => ‖G z‖ := by
  rw [← (pairMap_injective ν).summable_iff (fun z hz => by
    by_contra hne
    exact hz (pairMap_range ν (h0 z (norm_ne_zero_iff.mp hne))))]
  refine (summable_sigma_of_nonneg (f := fun z => ‖G (pairMap ν z)‖) fun z => norm_nonneg _).mpr ?_
  refine ⟨fun N => (hasSum_fintype _).summable, hs.congr fun N => ?_⟩
  rw [tsum_fintype, Fintype.sum_prod_type]
  rfl

theorem fibre_hasSum {G : A × A → ℂ} (h0 : ∀ z, G z ≠ 0 → ν z.1 = ν z.2)
    (hs : Summable fun z => ‖G z‖) :
    HasSum (fun N => ∑ p : {a // ν a = N}, ∑ q : {a // ν a = N}, G (p.1, q.1)) (∑' z, G z) := by
  have h₁ : HasSum (G ∘ pairMap ν) (∑' z, G z) := by
    rw [(pairMap_injective ν).hasSum_iff fun z hz => by
      by_contra hne
      exact hz (pairMap_range ν (h0 z hne))]
    exact hs.of_norm.hasSum
  refine (h₁.sigma fun N => hasSum_fintype _).congr_fun fun N => ?_
  rw [Fintype.sum_prod_type]
  rfl

end Fibre

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### One-copy weights -/

/-- The weight of the kernel `S` against a family of sector matrices. -/
def wt (κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ) (S : Config hard → Config hard → ℂ)
    (z : Config hard × Config hard) : ℂ := lift κ z.1 z.2 * S z.2 z.1

omit [DecidableEq X] in
theorem wt_ne {κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ}
    {S : Config hard → Config hard → ℂ} (z : Config hard × Config hard) (h : wt κ S z ≠ 0) :
    number z.1 = number z.2 := lift_ne (left_ne_zero_of_mul h)

/-- Sector matrices whose entries decay faster than exponentially. -/
def Light (κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ) : Prop :=
  Decay fun N => ∑ p, ∑ q, ‖κ N p q‖

theorem wt_summable {κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ} (hκ : Light κ)
    {S : Config hard → Config hard → ℂ} (hS : Mild S) : Summable fun z => ‖wt κ S z‖ := by
  refine fibre_summable (ν := number (hard := hard)) wt_ne ?_
  have hb := hS.block
  refine (Decay.mono (hκ.mul_EB hb fun N => norm_nonneg _) fun N => ?_).summable fun N =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [wt, lift_sector, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_entry_le (block S N) q p) (norm_nonneg _)

theorem wt_hasSum {κ : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ} (hκ : Light κ)
    {S : Config hard → Config hard → ℂ} (hS : Mild S) :
    HasSum (fun N => trace (κ N * block S N)) (∑' z, wt κ S z) := by
  refine (fibre_hasSum (ν := number (hard := hard)) wt_ne (wt_summable hκ hS)).congr_fun fun N => ?_
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [wt, lift_sector]
  rfl

/-! ### Two-copy sums -/

abbrev Wt (hard : X → Bool) : Type := Config hard × Config hard → ℂ

/-- The product weight on two-copy pairs. -/
def tw (g h : Wt hard) (z : (Config hard × Config hard) × (Config hard × Config hard)) : ℂ :=
  g (z.1.1, z.2.1) * h (z.1.2, z.2.2)

theorem tw_hasSum {g h : Wt hard} (hg : Summable fun z => ‖g z‖) (hh : Summable fun z => ‖h z‖)
    (g0 : ∀ z, g z ≠ 0 → number z.1 = number z.2) (h0 : ∀ z, h z ≠ 0 → number z.1 = number z.2) :
    HasSum (fun M => ∑ p : Sector₂ hard M, ∑ q : Sector₂ hard M, tw g h (p.1, q.1))
      ((∑' z, g z) * ∑' z, h z) := by
  let e := Equiv.prodProdProdComm (Config hard) (Config hard) (Config hard) (Config hard)
  have hs : Summable fun z => ‖tw g h z‖ := by
    have := hg.mul_norm hh
    rw [← e.summable_iff] at this
    exact this
  have ht : ∑' z, tw g h z = (∑' z, g z) * ∑' z, h z := by
    rw [tsum_mul_tsum_of_summable_norm hg hh, ← e.tsum_eq]
    rfl
  rw [← ht]
  exact fibre_hasSum (A := Config hard × Config hard) (ν := fun p => number p.1 + number p.2)
    (fun z hz => by
      have h₁ := g0 _ (left_ne_zero_of_mul hz)
      have h₂ := h0 _ (right_ne_zero_of_mul hz)
      change number z.1.1 = number z.2.1 at h₁
      change number z.1.2 = number z.2.2 at h₂
      change number z.1.1 + number z.1.2 = number z.2.1 + number z.2.2
      rw [h₁, h₂]) hs

/-- The kernel `S ⊗ T` on two copies. -/
def ker2 (S T : Config hard → Config hard → ℂ) : Entry₂ hard := fun p q => S p.1 q.1 * T p.2 q.2

/-- Sum over sectors of a two-copy trace whose weight is a product. -/
theorem trace_product_hasSum {κ κ' : (N : ℕ) → Matrix (Sector hard N) (Sector hard N) ℂ}
    (hκ : Light κ) (hκ' : Light κ') {S T : Config hard → Config hard → ℂ} (hS : Mild S)
    (hT : Mild T) {E : (M : ℕ) → Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ}
    (hE : ∀ M p q, E M p q = lift κ p.1.1 q.1.1 * lift κ' p.1.2 q.1.2) :
    HasSum (fun M => trace (E M * block₂ (ker2 S T) M)) ((∑' z, wt κ S z) * ∑' z, wt κ' T z) := by
  refine (tw_hasSum (wt_summable hκ hS) (wt_summable hκ' hT) wt_ne wt_ne).congr_fun fun M => ?_
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hE, tw, wt, wt, block₂, ker2]
  ring

end Bec.Soft

#print axioms Bec.Soft.trace_product_hasSum
