import Main
import SoftLimit

/-! The hard-core model of Theorem 1 is the case `U = ∞` of the model of Theorem 2. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology ENNReal
open Matrix Filter

namespace Bec.HardBridge

open Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Occupations of hard-core sites. -/
abbrev Occupied (X : Type) : Type := ChallengeSoft.Config fun _ : X => true

/-- A set of occupied sites, as an occupation function. -/
def E : (X → Bool) ≃ Occupied X where
  toFun p := ⟨fun x => (p x).toNat, fun x _ => Bool.toNat_le (p x)⟩
  invFun n := fun x => decide (n.1 x = 1)
  left_inv p := funext fun x => by cases h : p x <;> simp [h]
  right_inv n := Subtype.ext (funext fun x => by
    have := n.2 x rfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h])

omit [Fintype X] [DecidableEq X] in
theorem E_apply (p : X → Bool) (x : X) : (E p).1 x = (p x).toNat := rfl

omit [Fintype X] in
theorem add_single {p r : X → Bool} {x : X} :
    (E p).1 = (E r).1 + Pi.single x 1 ↔ p x = true ∧ r = Function.update p x false := by
  constructor
  · intro h
    have hx := congrFun h x
    rw [Pi.add_apply, Pi.single_eq_same, E_apply, E_apply] at hx
    have h₁ : p x = true ∧ r x = false := by
      cases hp : p x <;> cases hr : r x <;> simp [hp, hr] at hx ⊢
    refine ⟨h₁.1, funext fun z => ?_⟩
    by_cases hz : z = x
    · subst hz
      rw [Function.update_self, h₁.2]
    · have h₂ := congrFun h z
      rw [Pi.add_apply, Pi.single_eq_of_ne hz, add_zero, E_apply, E_apply] at h₂
      rw [Function.update_of_ne hz]
      cases hp : p z <;> cases hr : r z <;> simp [hp, hr] at h₂ ⊢
  · rintro ⟨hp, rfl⟩
    funext z
    rw [Pi.add_apply, E_apply, E_apply]
    by_cases hz : z = x
    · subst hz
      rw [Function.update_self, Pi.single_eq_same, hp]
      rfl
    · rw [Function.update_of_ne hz, Pi.single_eq_of_ne hz, add_zero]

theorem ann_E (x : X) (r p : X → Bool) : ChallengeSoft.ann x (E r) (E p) =
    if p x = true ∧ r = Function.update p x false then 1 else 0 := by
  unfold ChallengeSoft.ann
  by_cases h : p x = true ∧ r = Function.update p x false
  · rw [if_pos (add_single.mpr h), if_pos h, E_apply, h.1]
    simp
  · rw [if_neg (fun h' => h (add_single.mp h')), if_neg h]

/-- The hopping matrices agree. -/
theorem hop_E (x y : X) (p q : X → Bool) :
    ChallengeSoft.hop x y (E p) (E q) = Challenge.hop x y p q := by
  rw [SiteAlgebra.hop_apply]
  unfold ChallengeSoft.hop ChallengeSoft.cre
  rw [← (E (X := X)).tsum_eq, tsum_eq_single (Function.update p x false)]
  · rw [ann_E, ann_E]
    by_cases hp : p x = true <;> by_cases hq : q y = true <;> simp [hp, hq]
  · intro r hr
    rw [ann_E, if_neg (fun h => hr h.2), zero_mul]

theorem hop_number {x y : X} {p q : Occupied X} (h : ChallengeSoft.hop x y p q ≠ 0) :
    ChallengeSoft.number p = ChallengeSoft.number q := by
  rw [hop_eq] at h
  have := (((Sh1.rai x).mul (Sh1.low y)) p.1 q.1 q.2 h).2
  change ChallengeSoft.number p + (0 + 1) = ChallengeSoft.number q + (1 + 0) at this
  omega

variable (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (s : ℝ)

/-- The Hamiltonians agree. -/
theorem ham_E (p q : X → Bool) :
    ChallengeSoft.ham w U v a s (E p) (E q) = Challenge.hamiltonian w v a s p q := by
  have hd : ∑ x, (v x : ℂ) * Challenge.hop x x p q =
      if E p = E q then (ChallengeSoft.energy U v (E p) : ℂ) else 0 := by
    split_ifs with h
    · have h' := (E (X := X)).injective h
      subst h'
      unfold ChallengeSoft.energy
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [SiteAlgebra.hop_apply, E_apply]
      cases hp : p x <;> simp [hp]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [SiteAlgebra.hop_apply, if_neg, mul_zero]
      rintro ⟨h₁, h₂, h₃⟩
      refine h (congrArg E (funext fun z => ?_))
      by_cases hz : z = x
      · rw [hz, h₁, h₂]
      · have := congrFun h₃ z
        rwa [Function.update_of_ne hz, Function.update_of_ne hz] at this
  unfold ChallengeSoft.ham Challenge.hamiltonian
  rw [Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.sum_apply, ← hd]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hop_E]

theorem ham_number {p q : Occupied X} (h : ChallengeSoft.ham w U v a s p q ≠ 0) :
    ChallengeSoft.number p = ChallengeSoft.number q := by
  by_contra hn
  refine h ?_
  unfold ChallengeSoft.ham
  rw [if_neg (fun e => hn (congrArg _ e)), add_zero, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [not_not.mp fun h' => hn (hop_number h'), mul_zero]

/-! ### Sectors -/

/-- The inclusion of one sector. -/
def Q (X : Type) [Fintype X] [DecidableEq X] (N : ℕ) :
    Matrix (X → Bool) (ChallengeSoft.Sector (fun _ : X => true) N) ℂ :=
  fun p q => if E p = q.1 then 1 else 0

variable {w U v a s}
variable {S S' : Challenge.Op X} {T T' : Occupied X → Occupied X → ℂ} {N : ℕ}

theorem mul_Q (S : Challenge.Op X) (p : X → Bool) (q : ChallengeSoft.Sector (fun _ : X => true) N) :
    (S * Q X N) p q = S p (E.symm q.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (E.symm q.1)]
  · rw [Q, if_pos (E.apply_symm_apply _), mul_one]
  · intro r _ hr
    rw [Q, if_neg (fun h => hr (by rw [← h, E.symm_apply_apply])), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem Q_mul {B : Matrix (ChallengeSoft.Sector (fun _ : X => true) N)
    (ChallengeSoft.Sector (fun _ : X => true) N) ℂ} (r q : ChallengeSoft.Sector (fun _ : X => true) N) :
    (Q X N * B) (E.symm r.1) q = B r q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Q, if_pos (E.apply_symm_apply _), one_mul]
  · intro r' _ hr
    rw [Q, if_neg (fun h => hr (Subtype.ext (by rw [← h, E.apply_symm_apply]))), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Matrices that agree and conserve the number commute with the inclusion. -/
theorem intertwine (h : ∀ p q, T (E p) (E q) = S p q)
    (hc : ∀ p q, T p q ≠ 0 → ChallengeSoft.number p = ChallengeSoft.number q) (N : ℕ) :
    S * Q X N = Q X N * ChallengeSoft.block T N := by
  ext p q
  rw [mul_Q, ← h, E.apply_symm_apply]
  by_cases hp : ChallengeSoft.number (E p) = N
  · have e := Q_mul (B := ChallengeSoft.block T N) ⟨E p, hp⟩ q
    rw [E.symm_apply_apply] at e
    rw [e]
    rfl
  · rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ => by
      rw [Q, if_neg (fun h' => hp (by rw [h', r.2])), zero_mul]]
    by_contra hne
    exact hp ((hc _ _ hne).trans q.2)

/-- The trace is the sum over the sectors. -/
theorem trace_hasSum {M : Challenge.Op X} {B : ∀ N, Matrix (ChallengeSoft.Sector (fun _ : X => true) N)
    (ChallengeSoft.Sector (fun _ : X => true) N) ℂ} (h : ∀ N, M * Q X N = Q X N * B N) :
    HasSum (fun N => trace (B N)) (trace M) := by
  have e (N : ℕ) : trace (B N) =
      ∑ p : X → Bool, if N = ChallengeSoft.number (E p) then M p p else 0 := by
    have h₁ (q : ChallengeSoft.Sector (fun _ : X => true) N) : B N q q = M (E.symm q.1) (E.symm q.1) := by
      rw [← Q_mul (B := B N) q q, ← h N, mul_Q]
    unfold Matrix.trace
    simp only [Matrix.diag_apply, h₁]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun q _ => E.symm q.1) (fun q _ => ?_) (fun q _ r _ hqr => ?_)
      (fun p hp => ?_) fun q _ => rfl
    · rw [Finset.mem_filter, E.apply_symm_apply]
      exact ⟨Finset.mem_univ _, q.2.symm⟩
    · exact Subtype.ext (E.symm.injective hqr)
    · exact ⟨⟨E p, (Finset.mem_filter.mp hp).2.symm⟩, Finset.mem_univ _, E.symm_apply_apply p⟩
  simp only [e]
  exact hasSum_sum fun p _ => hasSum_ite_eq (ChallengeSoft.number (E p)) (M p p)

theorem heat_intertwine (β : ℝ) (N : ℕ) : Challenge.heat (Challenge.hamiltonian w v a s) β * Q X N =
    Q X N * ChallengeSoft.heat (ChallengeSoft.ham w U v a s) β N := by
  refine (exp_intertwine ?_).symm
  rw [Matrix.mul_smul, Matrix.smul_mul,
    intertwine (ham_E w U v a s) (fun p q => ham_number w U v a s) N]

/-- The partition sums agree. -/
theorem partition_eq (β : ℝ) : ChallengeSoft.partition (fun _ : X => true) w U v a β s =
    (trace (Challenge.heat (Challenge.hamiltonian w v a s) β)).re :=
  (Complex.hasSum_re (trace_hasSum fun N => heat_intertwine (U := U) β N)).tsum_eq

theorem curvature_eq (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (β : ℝ) :
    ChallengeSoft.curvature (fun _ : X => true) w U v a β = Challenge.curvature w v a β := by
  unfold ChallengeSoft.curvature Challenge.curvature Challenge.freeEnergy
  simp only [partition_eq]

/-- The correlations agree. -/
theorem corr_eq (hw : ∀ x y, w x y = w y x) (β : ℝ) (x y : X) :
    ChallengeSoft.corr (fun _ : X => true) w U v β x y = Challenge.corr w v β x y := by
  have h (N : ℕ) : (Challenge.heat (Challenge.hamiltonian w v (fun _ _ => 0) 0) β * Challenge.hop x y) *
      Q X N = Q X N * (ChallengeSoft.heat (ChallengeSoft.ham w U v (fun _ _ => 0) 0) β N *
        ChallengeSoft.block (ChallengeSoft.hop x y) N) := by
    rw [Matrix.mul_assoc, intertwine (hop_E x y) (fun p q => hop_number) N, ← Matrix.mul_assoc,
      heat_intertwine (U := U), Matrix.mul_assoc]
  have h₁ := (Complex.hasSum_re (trace_hasSum h)).tsum_eq
  have hZ : (trace (Challenge.heat (Challenge.hamiltonian w v (fun _ _ => 0) 0) β)).im = 0 := by
    have hH := Cooling.hamiltonian_isHermitian v hw
    have hs : ((-β : ℂ) • Challenge.hamiltonian w v (fun _ _ => 0) 0).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hH.eq]
      congr 1
      rw [star_neg]
      exact congrArg Neg.neg (Complex.conj_ofReal β)
    have e : star (trace (Challenge.heat (Challenge.hamiltonian w v (fun _ _ => 0) 0) β)) = _ :=
      (Matrix.trace_conjTranspose _).symm.trans (congrArg trace hs.exp.eq)
    exact Complex.conj_eq_iff_im.mp e
  unfold ChallengeSoft.corr Challenge.corr Challenge.expect
  rw [h₁, partition_eq]
  set z := trace (Challenge.heat (Challenge.hamiltonian w v (fun _ _ => 0) 0) β)
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by rw [hZ, Complex.ofReal_im])
  conv_rhs => rw [hz, Complex.div_ofReal_re]

/-! ### Theorem 1 with the definitions of Theorem 2 -/

open Challenge (Torus torusWeights torusPhase normSq profile bound)
open ChallengeLimit (gibbsCorr response minStiffness stiffness green)

variable {d L : ℕ} {t μ : ℝ} {β : ℝ≥0∞}

theorem hardAt_top (d L : ℕ) : ChallengeLimit.hardAt d L ∞ = fun _ => true :=
  funext fun _ => decide_eq_true rfl

/-- The correlation of the hard-core model of Theorem 1. -/
theorem gibbsCorr_top (t μ b : ℝ) (x y : Torus d L) :
    gibbsCorr t ∞ μ b x y = Challenge.corr (torusWeights t) (fun _ => -μ) b x y := by
  rw [gibbsCorr, hardAt_top]
  exact corr_eq (TorusGeom.weight_symm t) b x y

/-- The stiffness of the hard-core model of Theorem 1. -/
theorem response_top (t μ b : ℝ) (a : Torus d L → ℝ) :
    response t ∞ μ a b = Challenge.stiffness t μ b a := by
  rw [response, hardAt_top, curvature_eq]
  rfl

/-- The condensate of the hard-core model of Theorem 1. -/
theorem condensate_top (ht : 0 < t) {b : ℝ} (hb : 0 < b) :
    (∑ r : Torus d L, gibbsCorr t ∞ μ b 0 r) / vol (Torus d L) = Challenge.condensate d L t μ b := by
  have hV := (vol_pos (X := Torus d L)).ne'
  have hT := (defined (d := d) (L := L) (μ := μ) ht ENNReal.zero_lt_top).2.2.2.1
  have e (x : Torus d L) : ∑ y : Torus d L, Challenge.corr (torusWeights t) (fun _ => -μ) b x y =
      ∑ r : Torus d L, gibbsCorr t ∞ μ b 0 r := by
    rw [← Equiv.sum_comp (Equiv.addLeft x) fun y => Challenge.corr (torusWeights t) (fun _ => -μ) b x y]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Equiv.coe_addLeft, ← gibbsCorr_top]
    exact hT b x r hb
  rw [Challenge.condensate, Finset.sum_congr rfl fun x _ => e x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change _ = vol (Torus d L) * _ / vol (Torus d L) ^ 2
  field_simp

/-- Theorem 1, for `0 < β ≤ ∞`, with the definitions of Theorem 2 at `U = ∞`. -/
theorem hardCore_unified (d L : ℕ) (t μ : ℝ) (β : ℝ≥0∞) (ht : 0 < t) (hβ : 0 < β)
    (hn : 1 / ((L : ℝ) + 3) < ChallengeLimit.condensate d L t ∞ μ β) :
    (bound L (ChallengeLimit.condensate d L t ∞ μ β) : EReal) ≤ minStiffness d L t ∞ μ β := by
  refine le_iInf fun k => EReal.coe_le_coe_iff.mpr ?_
  have hU : (0 : ℝ≥0∞) < ∞ := ENNReal.zero_lt_top
  have h₁ : Tendsto (Challenge.condensate d L t μ) (Bf β)
      (𝓝 (ChallengeLimit.condensate d L t ∞ μ β)) := by
    have h : Tendsto (fun b => (∑ r : Torus d L, gibbsCorr t ∞ μ b 0 r) / vol (Torus d L)) (Bf β)
        (𝓝 (ChallengeLimit.condensate d L t ∞ μ β)) :=
      (tendsto_finset_sum _ fun r _ => thermal_tendsto β (gibbs_cool ht hU 0 r)).div_const _
    exact h.congr' ((Bf_pos hβ).mono fun b hb => condensate_top ht hb)
  have h₂ : Tendsto (fun b => Challenge.stiffness t μ b (profile k.1.1 k.1.2)) (Bf β)
      (𝓝 (stiffness t ∞ μ β (profile k.1.1 k.1.2))) :=
    (thermal_tendsto β (response_cool ht hU _)).congr fun b => response_top t μ b _
  have h₃ : ContinuousAt (bound L) (ChallengeLimit.condensate d L t ∞ μ β) := by
    unfold bound
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_pos.mpr hn).ne'))
  refine le_of_tendsto_of_tendsto (h₃.tendsto.comp h₁) h₂ ?_
  filter_upwards [h₁.eventually_const_lt hn, Bf_pos hβ] with b hb hb₀
  exact (Bec.hardCoreFinite d L t μ ht k.1.1 k.1.2 k.2.1 k.2.2).1 b hb₀ hb

end Bec.HardBridge

#print axioms Bec.HardBridge.corr_eq
#print axioms Bec.HardBridge.hardCore_unified
