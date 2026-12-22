import SoftRotate
import SoftValues
import Reflect

/-! The reflection comparison for soft and hard-core sites. One system is written as two copies of a
half, and the two copies are rotated on that half. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone Reflect

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {v : X → ℝ} (R : Mirror w v)

/-! ### One system as two copies of a half -/

open Classical in
/-- The sites of the half. -/
def half : Finset X := Finset.univ.filter R.A

omit [DecidableEq X] in
theorem mem_half {x : X} : x ∈ half R ↔ R.A x := by simp [half]

open Classical in
/-- The mirror occupations go to the second copy. -/
def emb (q : Occ X) : Occ2 X :=
  (fun x => if R.A (R.θ x) then 0 else q x, fun x => if R.A x then q (R.θ x) else 0)

omit [Fintype X] [DecidableEq X] in
theorem emb_injective : Function.Injective (emb R) := by
  intro p q h
  funext x
  by_cases hx : R.A (R.θ x)
  · have := congrFun (congrArg Prod.snd h) (R.θ x)
    simpa [emb, hx, R.invol] using this
  · have := congrFun (congrArg Prod.fst h) x
    simpa [emb, hx] using this

def permR : Equiv.Perm X := ⟨R.θ, R.θ, R.invol, R.invol⟩

omit [DecidableEq X] in
theorem emb_num (q : Occ X) : num2 (emb R q) = num q := by
  classical
  have h : ∑ x, (if R.A x then q (R.θ x) else 0) = ∑ x, if R.A (R.θ x) then q x else 0 := by
    refine Eq.trans ?_ (Equiv.sum_comp (permR R) _)
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = if R.A (R.θ (R.θ x)) then q (R.θ x) else 0
    rw [R.invol]
  change ∑ x, (if R.A (R.θ x) then 0 else q x) + ∑ x, (if R.A x then q (R.θ x) else 0) = ∑ x, q x
  rw [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- The constraint is symmetric. -/
def Inv (hard : X → Bool) : Prop := ∀ x, hard (R.θ x) = hard x

variable {R} in
omit [Fintype X] [DecidableEq X] in
theorem emb_good (hi : Inv R hard) {q : Occ X} : good hard (emb R q) ↔ ok hard q := by
  constructor
  · intro h x hx
    by_cases hA : R.A (R.θ x)
    · have := h.2 (R.θ x) (by rw [hi, hx])
      simpa [emb, hA, R.invol] using this
    · have := h.1 x hx
      simpa [emb, hA] using this
  · intro h
    constructor <;> intro x hx <;> simp only [emb] <;> split_ifs
    · exact Nat.zero_le _
    · exact h x hx
    · exact h _ (by rw [hi, hx])
    · exact Nat.zero_le _

/-! ### Images of operators -/

/-- `T₂` acts on the image of the embedding as `T` acts before it. -/
def Img (T₂ : Op2 X) (T : Op1 X) : Prop :=
  ∀ r q, ent T₂ r (emb R q) = open Classical in if ∃ p, r = emb R p then ent T (Classical.epsilon fun p => r = emb R p) q else 0

variable {R}

omit [Fintype X] [DecidableEq X] in
theorem eps_emb (p : Occ X) : (Classical.epsilon fun p' => emb R p = emb R p') = p :=
  (emb_injective R (Classical.epsilon_spec (p := fun p' => emb R p = emb R p') ⟨p, rfl⟩)).symm

omit [Fintype X] [DecidableEq X] in
theorem img_iff {T₂ : Op2 X} {T : Op1 X} : Img R T₂ T ↔
    (∀ p q, ent T₂ (emb R p) (emb R q) = ent T p q) ∧
    ∀ r q, ent T₂ r (emb R q) ≠ 0 → ∃ p, r = emb R p := by
  classical
  constructor
  · intro h
    refine ⟨fun p q => ?_, fun r q hr => ?_⟩
    · rw [h, if_pos ⟨p, rfl⟩, eps_emb]
    · by_contra hn
      exact hr (by rw [h, if_neg hn])
  · rintro ⟨h₁, h₂⟩ r q
    split_ifs with hr
    · obtain ⟨p, rfl⟩ := hr
      rw [h₁, eps_emb]
    · by_contra hne
      exact hr (h₂ r q hne)

omit [Fintype X] [DecidableEq X] in
theorem Img.mul {S₂ T₂ : Op2 X} {S T : Op1 X} (hS : Img R S₂ S) (hT : Img R T₂ T) :
    Img R (S₂ * T₂) (S * T) := by
  classical
  rw [img_iff] at *
  refine ⟨fun p q => ?_, fun r q hr => ?_⟩
  · rw [ent_mul, ent_mul]
    symm
    refine Finset.sum_of_injOn (emb R) (emb_injective R).injOn (fun r hr => ?_) (fun r hr hn => ?_)
      fun r _ => by rw [hS.1, hT.1]
    · have : ent T r q ≠ 0 := Finsupp.mem_support_iff.mp hr
      rw [← hT.1] at this
      exact Finsupp.mem_support_iff.mpr this
    · have hne : ent T₂ r (emb R q) ≠ 0 := Finsupp.mem_support_iff.mp hr
      obtain ⟨s, rfl⟩ := hT.2 r q hne
      rw [hT.1] at hne
      exact absurd ⟨s, Finsupp.mem_support_iff.mpr hne, rfl⟩ hn
  · obtain ⟨s, h₁, h₂⟩ := exists_mid hr
    obtain ⟨p, rfl⟩ := hT.2 s q h₂
    exact hS.2 r p h₁

/-- Images of the ladder operators. -/
def Bl (R : Mirror w v) (hard : X → Bool) (x : X) : Op2 X := open Classical in
  if R.A (R.θ x) then ten 1 (low hard (R.θ x)) else ten (low hard x) 1
def Bd (R : Mirror w v) (hard : X → Bool) (x : X) : Op2 X := open Classical in
  if R.A (R.θ x) then ten 1 (rai hard (R.θ x)) else ten (rai hard x) 1

omit [Fintype X] in
theorem emb_update (q : Occ X) (x : X) (n : ℕ) : emb R (Function.update q x n) =
    open Classical in if R.A (R.θ x) then ((emb R q).1, Function.update (emb R q).2 (R.θ x) n)
      else (Function.update (emb R q).1 x n, (emb R q).2) := by
  split_ifs with hx <;> refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
    simp only [emb]
  · split_ifs with hy
    · rfl
    · rw [Function.update_of_ne fun e => hy (by rw [e]; exact hx)]
  · by_cases hy : y = R.θ x
    · subst hy
      simp [hx, R.invol]
    · rw [Function.update_of_ne hy]
      split_ifs
      · rw [Function.update_of_ne fun e => hy (by rw [← e, R.invol])]
      · rfl
  · by_cases hy : y = x
    · subst hy
      simp [hx]
    · rw [Function.update_of_ne hy, Function.update_of_ne hy]
  · split_ifs with hy
    · rw [Function.update_of_ne fun e => hx (by rw [← e, R.invol]; exact hy)]
    · rfl

omit [Fintype X] in
theorem img_loc (x : X) (g : ℕ → ℂ) (d : ℕ → ℕ) : Img R (open Classical in
    if R.A (R.θ x) then ten 1 (loc (R.θ x) g d) else ten (loc x g d) 1) (loc x g d) := by
  classical
  have key (r : Occ2 X) (q : Occ X) : ent (if R.A (R.θ x) then ten 1 (loc (R.θ x) g d)
      else ten (loc x g d) 1) r (emb R q) =
      if r = emb R (Function.update q x (d (q x))) then g (q x) else 0 := by
    have hl (y : X) (p q : Occ X) : ent (loc y g d) p q =
        if p = Function.update q y (d (q y)) then g (q y) else 0 := by
      rw [ent, loc_single, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [emb_update]
    split_ifs with hx h h
    · rw [ent_ten, ent_one, hl, h]
      simp [emb, hx, R.invol]
    · rw [ent_ten, ent_one, hl]
      by_contra hne
      have h₁ := left_ne_zero_of_mul hne
      have h₂ := right_ne_zero_of_mul hne
      simp only [ne_eq, ite_eq_right_iff, not_forall] at h₁ h₂
      obtain ⟨h₁, _⟩ := h₁
      obtain ⟨h₂, _⟩ := h₂
      refine h (Prod.ext h₁ ?_)
      rw [h₂]
      simp [emb, hx, R.invol]
    · rw [ent_ten, ent_one, hl, h]
      simp [emb, hx]
    · rw [ent_ten, ent_one, hl]
      by_contra hne
      have h₁ := left_ne_zero_of_mul hne
      have h₂ := right_ne_zero_of_mul hne
      simp only [ne_eq, ite_eq_right_iff, not_forall] at h₁ h₂
      obtain ⟨h₁, _⟩ := h₁
      obtain ⟨h₂, _⟩ := h₂
      refine h (Prod.ext ?_ h₂)
      rw [h₁]
      simp [emb, hx]
  rw [img_iff]
  refine ⟨fun p q => ?_, fun r q hr => ?_⟩
  · rw [key, ent, loc_single, Finsupp.single_apply]
    exact if_congr ((emb_injective R).eq_iff.trans eq_comm) rfl rfl
  · rw [key] at hr
    split_ifs at hr with h
    · exact ⟨_, h⟩
    · exact absurd rfl hr

omit [Fintype X] in
theorem img_low (hi : Inv R hard) (x : X) : Img R (Bl R hard x) (low hard x) := by
  have := img_loc (R := R) x (lowC (hard x)) fun n => n - 1
  rw [Bl, low, low, hi]
  exact this

omit [Fintype X] in
theorem img_rai (hi : Inv R hard) (x : X) : Img R (Bd R hard x) (rai hard x) := by
  have := img_loc (R := R) x (raiC (hard x)) fun n => n + 1
  rw [Bd, rai, rai, hi]
  exact this

/-! ### The embedding of one sector -/

variable (R) in
def Jm (hard : X → Bool) (N : ℕ) : Matrix (Sector₂ hard N) (Sector hard N) ℂ :=
  fun r q => if occ r = emb R q.1.1 then 1 else 0

theorem exists_emb (hi : Inv R hard) {N : ℕ} (q : Sector hard N) :
    ∃ r : Sector₂ hard N, occ r = emb R q.1.1 :=
  exists_occ ((emb_good hi).mpr q.1.2) ((emb_num R _).trans q.2)

theorem exists_pre (hi : Inv R hard) {N : ℕ} {r : Sector₂ hard N} {p : Occ X} (h : occ r = emb R p) :
    ∃ q : Sector hard N, q.1.1 = p :=
  ⟨⟨⟨p, (emb_good hi).mp (h ▸ occ_good r)⟩, by
    have := occ_num r
    rw [h, emb_num] at this
    exact this⟩, rfl⟩

theorem Jm_mul (hi : Inv R hard) {T₂ : Op2 X} {T : Op1 X} (h : Img R T₂ T) (N : ℕ) :
    mat hard N N T₂ * Jm R hard N = Jm R hard N * block (word hard T) N := by
  obtain ⟨h₁, h₂⟩ := img_iff.mp h
  ext r q
  obtain ⟨q', hq'⟩ := exists_emb hi q
  have e₁ : (mat hard N N T₂ * Jm R hard N) r q = ent T₂ (occ r) (emb R q.1.1) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q']
    · rw [mat, Jm, if_pos hq', mul_one, hq']
    · intro s _ hs
      rw [Jm, if_neg fun e => hs (occ_injective (e.trans hq'.symm)), mul_zero]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [e₁, Matrix.mul_apply]
  by_cases hr : ∃ p, occ r = emb R p
  · obtain ⟨p, hp⟩ := hr
    obtain ⟨p', rfl⟩ := exists_pre hi hp
    rw [Finset.sum_eq_single p', Jm, if_pos hp, one_mul, hp, h₁]
    · rfl
    · intro s _ hs
      rw [Jm, if_neg, zero_mul]
      intro e
      exact hs (Subtype.ext (Subtype.ext (emb_injective R (e.symm.trans hp))))
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [Finset.sum_eq_zero fun s _ => ?_]
    · by_contra hne
      exact hr (h₂ _ _ hne)
    · rw [Jm, if_neg fun e => hr ⟨_, e⟩, zero_mul]

theorem Jm_diagonal (hi : Inv R hard) {N : ℕ} {d₂ : Occ2 X → ℂ} {d : Occ X → ℂ}
    (h : ∀ q, d₂ (emb R q) = d q) :
    diagonal (fun r : Sector₂ hard N => d₂ (occ r)) * Jm R hard N =
      Jm R hard N * diagonal fun q : Sector hard N => d q.1.1 := by
  ext r q
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Jm]
  split_ifs with hr
  · rw [hr, h, mul_one, one_mul]
  · simp

theorem Jm_left (hi : Inv R hard) (N : ℕ) : (Jm R hard N)ᴴ * Jm R hard N = 1 := by
  ext p q
  obtain ⟨p', hp'⟩ := exists_emb hi p
  rw [Matrix.mul_apply, Finset.sum_eq_single p']
  · rw [Matrix.conjTranspose_apply, Jm, Jm, if_pos hp', hp', Matrix.one_apply]
    by_cases h : p = q
    · simp [h]
    · rw [if_neg h, if_neg fun e => h (Subtype.ext (Subtype.ext (emb_injective R e)))]
      simp
  · intro s _ hs
    rw [Matrix.conjTranspose_apply, Jm, if_neg fun e => hs (occ_injective (e.trans hp'.symm))]
    simp
  · intro hn
    exact absurd (Finset.mem_univ _) hn

open Classical in
/-- The image is the set of states with empty spectator sites. -/
def clean (R : Mirror w v) (r : Occ2 X) : Prop :=
  ∀ x, x ∉ half R → (R.A (R.θ x) → r.1 x = 0) ∧ r.2 x = 0

omit [DecidableEq X] in
theorem clean_iff (r : Occ2 X) : clean R r ↔ ∃ p, r = emb R p := by
  classical
  constructor
  · intro h
    refine ⟨fun x => if R.A (R.θ x) then r.2 (R.θ x) else r.1 x, ?_⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> simp only [emb]
    · split_ifs with hx
      · have : x ∉ half R := fun hm => R.disjoint x ((mem_half R).mp hm) hx
        exact (h x this).1 hx
      · rfl
    · split_ifs with hx h'
      · rw [R.invol]
      · exact absurd (by rwa [R.invol]) h'
      · exact (h x fun hm => hx ((mem_half R).mp hm)).2
  · rintro ⟨p, rfl⟩ x hx
    rw [mem_half] at hx
    exact ⟨fun h => by simp [emb, h], by simp [emb, hx]⟩

open Classical in
theorem Jm_right (hi : Inv R hard) (N : ℕ) : Jm R hard N * (Jm R hard N)ᴴ =
    diagonal fun r : Sector₂ hard N => if clean R (occ r) then (1 : ℂ) else 0 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hr : ∃ p, occ r = emb R p
  · obtain ⟨p, hp⟩ := hr
    obtain ⟨p', rfl⟩ := exists_pre hi hp
    rw [if_pos ((clean_iff _).mpr ⟨_, hp⟩), Finset.sum_eq_single p']
    · rw [Matrix.conjTranspose_apply, Jm, Jm, if_pos hp, ← hp, one_mul]
      by_cases e : r = s
      · simp [e]
      · rw [if_neg e, if_neg fun h => e (occ_injective h.symm)]
        simp
    · intro q _ hq
      rw [Jm, if_neg fun e => hq (Subtype.ext (Subtype.ext (emb_injective R (e.symm.trans hp)))),
        zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [if_neg fun h => hr ((clean_iff _).mp h), ite_self]
    exact Finset.sum_eq_zero fun q _ => by rw [Jm, if_neg fun e => hr ⟨_, e⟩, zero_mul]

/-! ### The change of basis -/

variable (R) in
/-- The change of basis from one sector to the folded states. -/
def Wm (hard : X → Bool) (N : ℕ) : Matrix (Sector₂ hard N) (Sector hard N) ℂ :=
  (VS hard (half R) N)ᴴ * Jm R hard N

theorem Wm_left (hi : Inv R hard) (N : ℕ) : (Wm R hard N)ᴴ * Wm R hard N = 1 := by
  rw [Wm, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (Jm R hard N), VS_unitary', Matrix.one_mul, Jm_left hi]

theorem Wm_right_nn (hi : Inv R hard) (N : ℕ) : Nn (Wm R hard N * (Wm R hard N)ᴴ) := by
  classical
  have h := VS_diagonal (hard := hard) (A := half R)
    (d := fun r => if clean R r then (1 : ℂ) else 0) (fun p q hpq => ?_) N
  · have e : Wm R hard N * (Wm R hard N)ᴴ =
        diagonal fun r : Sector₂ hard N => if clean R (occ r) then (1 : ℂ) else 0 := by
      rw [Wm, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Jm R hard N), Jm_right hi, h, ← Matrix.mul_assoc, VS_unitary,
        Matrix.one_mul]
    rw [e]
    intro p q
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp
  · refine if_congr (forall_congr' fun x => ?_) rfl rfl
    refine forall_congr' fun hx => ?_
    obtain ⟨h₁, h₂⟩ := hpq x hx
    rw [h₁, h₂]

/-- An operator identity in the folded basis gives one in the original sector. -/
theorem Wm_mul {N : ℕ} {T₂ T' : Matrix (Sector₂ hard N) (Sector₂ hard N) ℂ}
    {T : Matrix (Sector hard N) (Sector hard N) ℂ} (h₁ : T₂ * Jm R hard N = Jm R hard N * T)
    (h₂ : T₂ * VS hard (half R) N = VS hard (half R) N * T') :
    T' * Wm R hard N = Wm R hard N * T := by
  have h₃ : T' * (VS hard (half R) N)ᴴ = (VS hard (half R) N)ᴴ * T₂ := by
    calc T' * (VS hard (half R) N)ᴴ
        = (VS hard (half R) N)ᴴ * VS hard (half R) N * T' * (VS hard (half R) N)ᴴ := by
          rw [VS_unitary, Matrix.one_mul]
      _ = (VS hard (half R) N)ᴴ * T₂ * (VS hard (half R) N * (VS hard (half R) N)ᴴ) := by
          rw [Matrix.mul_assoc _ (VS hard (half R) N) T', ← h₂]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [VS_unitary', Matrix.mul_one]
  rw [Wm, ← Matrix.mul_assoc, h₃, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc]

/-- The trace with a nonnegative folded form is nonnegative. -/
theorem mirror_trace_nonneg (hi : Inv R hard) {N : ℕ}
    {G' T' : Matrix (Sector₂ hard N) (Sector₂ hard N) ℂ}
    {G T : Matrix (Sector hard N) (Sector hard N) ℂ} (hG : G' * Wm R hard N = Wm R hard N * G)
    (hT : T' * Wm R hard N = Wm R hard N * T) (hm : Metzler G') (hn : Nn T') :
    0 ≤ trace (NormedSpace.exp G * T) := by
  have hE : NormedSpace.exp G' * Wm R hard N = Wm R hard N * NormedSpace.exp G :=
    (exp_intertwine hG.symm).symm
  have e : trace (NormedSpace.exp G * T) =
      trace (NormedSpace.exp G' * T' * (Wm R hard N * (Wm R hard N)ᴴ)) := by
    calc trace (NormedSpace.exp G * T)
        = trace ((Wm R hard N)ᴴ * Wm R hard N * (NormedSpace.exp G * T)) := by
          rw [Wm_left hi, Matrix.one_mul]
      _ = trace ((Wm R hard N)ᴴ * (NormedSpace.exp G' * T' * Wm R hard N)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc (NormedSpace.exp G'), hT,
            ← Matrix.mul_assoc (NormedSpace.exp G'), hE, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  exact ((hm.exp.mul hn).mul (Wm_right_nn hi N)).trace

end Bec.Soft

#print axioms Bec.Soft.mirror_trace_nonneg
