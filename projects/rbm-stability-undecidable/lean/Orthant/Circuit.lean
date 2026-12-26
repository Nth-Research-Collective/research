import Orthant.Fluid
import Mathlib.LinearAlgebra.StdBasis

/-! # The network of an affine machine (Section 5 of the paper) -/

namespace Orthant
open Set

/-- An affine machine with states `St`, branches `Br` and registers `Rg`. -/
structure AM (𝕜 St Br Rg : Type) where
  src : Br → St
  tgt : Br → St
  lo : Br → Rg → 𝕜
  hi : Br → Rg → 𝕜
  a : Br → Rg → 𝕜
  c : Br → Rg → 𝕜

/-- Entries of a token: the scale `l`, the registers `r i`, the error flag `e`. -/
inductive En (Rg : Type) where
  | l | r (i : Rg) | e
  deriving DecidableEq, Fintype

/-- The gates. Names as in the paper: `bar`, `hat` are levels 1, 2; `loL`, `hiL`, `loR`, `hiR` level 3;
`p`, `p'` level 4; `ka`, `pb` level 5; `o` level 6; `ob` level 7. -/
inductive Gate (St Br Rg : Type) where
  | mem (σ : St) (x : En Rg)
  | bar (σ : St) (x : En Rg)
  | hat (σ : St) (x : En Rg)
  | loL (σ : St)
  | hiL (σ : St)
  | loR (β : Br) (i : Rg)
  | hiR (β : Br) (i : Rg)
  | p (β : Br)
  | p' (β : Br)
  | ka (β : Br)
  | pb (β : Br)
  | o (β : Br) (x : En Rg)
  | ob (σ : St) (x : En Rg)
  deriving DecidableEq, Fintype

section defs
variable {𝕜 St Br Rg : Type} [Field 𝕜] [LinearOrder 𝕜] [Fintype St] [Fintype Br] [Fintype Rg] [DecidableEq St]
  (m : AM 𝕜 St Br Rg) (A th : 𝕜)

def Gate.lev : Gate St Br Rg → ℕ
  | .mem _ _ => 0 | .bar _ _ => 1 | .hat _ _ => 2 | .loL _ => 3 | .hiL _ => 3 | .loR _ _ => 3 | .hiR _ _ => 3
  | .p _ => 4 | .p' _ => 4 | .ka _ => 5 | .pb _ => 5 | .o _ _ => 6 | .ob _ _ => 7

/-- A bound for all slopes and shifts. -/
def AM.g : 𝕜 := 1 + ∑ β, ∑ i, (m.a β i + |m.c β i|)
def AM.chi : 𝕜 := 8 * A * m.g / th
def AM.GG : 𝕜 := 1 / 2 + (A - 3 / 5) / (A - 1) * ((A - 1) / (10 * (A - 3 / 5)) + Fintype.card St * (4 * A * m.g))
def AM.mu : 𝕜 := 6 * m.GG A
/-- The caps `c_x`. -/
def AM.cc : En Rg → 𝕜
  | .e => m.mu A * th
  | _ => 4 * A * m.g

/-- The sum `υ_β` of all gates that measure the distance to the box of `β`. -/
def AM.ups (v : Gate St Br Rg → 𝕜) (β : Br) : 𝕜 :=
  v (.hat (m.src β) .e) + v (.loL (m.src β)) + v (.hiL (m.src β)) + ∑ i, (v (.loR β i) + v (.hiR β i))

/-- The weighted sum that a gate subtracts. -/
def AM.W (v : Gate St Br Rg → 𝕜) : Gate St Br Rg → 𝕜
  | .mem σ x => v (.ob σ x)
  | .bar σ x => v (.mem σ x)
  | .hat σ x => v (.bar σ x)
  | .loL σ => v (.hat σ .l)
  | .hiL σ => v (.bar σ .l)
  | .loR β i => m.lo β i * v (.bar (m.src β) .l) + v (.hat (m.src β) (.r i))
  | .hiR β i => v (.bar (m.src β) (.r i)) + m.hi β i * v (.hat (m.src β) .l)
  | .p β => m.ups v β
  | .p' β => m.ups v β
  | .ka β => v (.p β)
  | .pb β => v (.p β)
  | .o β .l => A * v (.bar (m.src β) .l) + m.chi A th * v (.ka β)
  | .o β (.r i) => A * (m.a β i * v (.bar (m.src β) (.r i)) + max (m.c β i) 0 * v (.bar (m.src β) .l)
      + max (-m.c β i) 0 * v (.hat (m.src β) .l)) + m.chi A th * v (.ka β)
  | .o β .e => m.mu A * v (.pb β) + 2 * m.mu A * v (.p' β)
  | .ob σ x => ∑ β, if m.tgt β = σ then v (.o β x) else 0

def AM.bb : Gate St Br Rg → 𝕜
  | .mem _ x => m.cc A th x
  | .bar _ _ => 4
  | .hat _ _ => 4
  | .loL _ => 1 / 2
  | .hiL _ => 2
  | .loR β i => 4 * m.lo β i
  | .hiR _ _ => 4
  | .p _ => 3 * th
  | .p' _ => 2 * th
  | .ka _ => th
  | .pb _ => 3 * th
  | .o _ .l => 4 * A
  | .o β (.r i) => 4 * A * (m.a β i + max (m.c β i) 0)
  | .o _ .e => 3 * m.mu A * th
  | .ob _ x => m.cc A th x

def phiG : Gate St Br Rg → 𝕜
  | .mem _ .l => 1
  | _ => 0

/-- The network of the machine. -/
def AM.net [DecidableEq Br] [DecidableEq Rg] : Net 𝕜 (Gate St Br Rg) where
  lev := Gate.lev
  b := m.bb A th
  w j i := m.W A th (Pi.single i 1) j
  φ := phiG
  A := A
end defs

section real
variable {St Br Rg : Type} [Fintype St] [Fintype Br] [Fintype Rg] [DecidableEq St] [DecidableEq Br] [DecidableEq Rg]
  {m : AM ℝ St Br Rg} {A th : ℝ}

/-- The assumptions on machine and constants. -/
structure Fits (m : AM ℝ St Br Rg) (A th : ℝ) : Prop where
  lo0 : ∀ β i, 0 ≤ m.lo β i
  lohi : ∀ β i, m.lo β i ≤ m.hi β i
  hi1 : ∀ β i, m.hi β i ≤ 1
  a0 : ∀ β i, 0 < m.a β i
  A2 : 2 ≤ A
  th0 : 0 < th
  th1 : th ≤ 1 / 32
  sep : ∀ β β', β ≠ β' → m.src β = m.src β' → ∃ i, m.hi β i + 24 * th ≤ m.lo β' i ∨ m.hi β' i + 24 * th ≤ m.lo β i

namespace Fits
variable (f : Fits m A th)
include f

theorem g_ge (β : Br) (i : Rg) : 1 + (m.a β i + |m.c β i|) ≤ m.g := by
  have nn : ∀ β i, 0 ≤ m.a β i + |m.c β i| := fun β i => add_nonneg (f.a0 β i).le (abs_nonneg _)
  have h1 := Finset.single_le_sum (f := fun i => m.a β i + |m.c β i|) (fun i _ => nn β i) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun β => ∑ i, (m.a β i + |m.c β i|))
    (fun β _ => Finset.sum_nonneg fun i _ => nn β i) (Finset.mem_univ β)
  unfold AM.g; beta_reduce at h1 h2; linarith
theorem g1 : 1 ≤ m.g := by
  have : 0 ≤ ∑ β, ∑ i, (m.a β i + |m.c β i|) := Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun i _ =>
    add_nonneg (f.a0 β i).le (abs_nonneg _)
  unfold AM.g; linarith
theorem chi0 : 0 < m.chi A th := by
  have := f.A2; have := f.th0; have := f.g1; unfold AM.chi; positivity
theorem chi_th : m.chi A th * th = 8 * A * m.g := by
  have := f.th0; unfold AM.chi; field_simp
theorem GG_ge : 1 / 2 ≤ m.GG A := by
  have h1 := f.A2; have := f.g1
  have : 0 ≤ (A - 3 / 5) / (A - 1) * ((A - 1) / (10 * (A - 3 / 5)) + Fintype.card St * (4 * A * m.g)) := by
    have a1 : 0 < A - 3 / 5 := by linarith
    have a2 : 0 < A - 1 := by linarith
    positivity
  unfold AM.GG; linarith
theorem mu0 : 3 ≤ m.mu A := by have := f.GG_ge; unfold AM.mu; linarith
theorem cc0 (x : En Rg) : 0 < m.cc A th x := by
  have := f.A2; have := f.th0; have := f.g1; have := f.mu0
  cases x <;> simp only [AM.cc] <;> positivity

theorem W_nonneg (v : Gate St Br Rg → ℝ) (hv : ∀ j, 0 ≤ v j) (j) : 0 ≤ m.W A th v j := by
  have h1 := f.A2; have h2 := f.chi0; have h3 := f.mu0
  have hu : ∀ β, 0 ≤ m.ups v β := fun β =>
    add_nonneg (add_nonneg (add_nonneg (hv _) (hv _)) (hv _)) (Finset.sum_nonneg fun i _ => add_nonneg (hv _) (hv _))
  cases j with
  | o β x =>
    cases x with
    | l => have := hv (.bar (m.src β) .l); have := hv (.ka β); simp only [AM.W]; positivity
    | r i =>
      have := hv (.bar (m.src β) .l); have := hv (.ka β); have := hv (.hat (m.src β) .l)
      have := hv (.bar (m.src β) (.r i)); have := (f.a0 β i).le
      have := le_max_right (m.c β i) 0; have := le_max_right (-m.c β i) 0
      simp only [AM.W]; positivity
    | e => have := hv (.pb β); have := hv (.p' β); simp only [AM.W]; positivity
  | loR β i => exact add_nonneg (mul_nonneg (f.lo0 β i) (hv _)) (hv _)
  | hiR β i => exact add_nonneg (hv _) (mul_nonneg ((f.lo0 β i).trans (f.lohi β i)) (hv _))
  | p β => exact hu β
  | p' β => exact hu β
  | ob σ x => exact Finset.sum_nonneg fun β _ => by split_ifs; exacts [hv _, le_rfl]
  | _ => exact hv _

omit f in
/-- `W` reads only allowed levels. -/
theorem W_zero (v : Gate St Br Rg → ℝ) (j : Gate St Br Rg)
    (hv : ∀ i, (j.lev = 0 ∧ i.lev = 7) ∨ (j.lev = 1 ∧ i.lev = 0) ∨ (2 ≤ j.lev ∧ 1 ≤ i.lev ∧ i.lev < j.lev) → v i = 0) :
    m.W A th v j = 0 := by
  have hu : ∀ β, j.lev = 4 → m.ups v β = 0 := fun β hj => by
    have z : ∀ i, 1 ≤ i.lev → i.lev < 4 → v i = 0 := fun i h1 h2 =>
      hv i (Or.inr (Or.inr ⟨by omega, h1, by omega⟩))
    simp [AM.ups, z, Gate.lev]
  cases j with
  | o β x => cases x <;> simp only [AM.W] <;> simp [hv, Gate.lev]
  | p β => exact hu β rfl
  | p' β => exact hu β rfl
  | ob σ x => exact Finset.sum_eq_zero fun β _ => by rw [hv _ (by simp [Gate.lev])]; simp
  | _ => simp [AM.W, hv, Gate.lev]

omit f in
theorem W_add (u v : Gate St Br Rg → ℝ) (j) : m.W A th (u + v) j = m.W A th u j + m.W A th v j := by
  have hu : ∀ β, m.ups (u + v) β = m.ups u β + m.ups v β := fun β => by
    simp only [AM.ups, Pi.add_apply, Finset.sum_add_distrib]; ring
  cases j with
  | o β x => cases x <;> simp only [AM.W, Pi.add_apply] <;> ring
  | p β => exact hu β
  | p' β => exact hu β
  | ob σ x =>
    simp only [AM.W, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by split_ifs <;> simp
  | _ => simp only [AM.W, Pi.add_apply] <;> ring
omit f in
theorem W_smul (r : ℝ) (v : Gate St Br Rg → ℝ) (j) : m.W A th (r • v) j = r * m.W A th v j := by
  have hu : ∀ β, m.ups (r • v) β = r * m.ups v β := fun β => by
    simp only [AM.ups, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  cases j with
  | o β x => cases x <;> simp only [AM.W, Pi.smul_apply, smul_eq_mul] <;> ring
  | p β => exact hu β
  | p' β => exact hu β
  | ob σ x =>
    simp only [AM.W, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by split_ifs <;> simp
  | _ => simp only [AM.W, Pi.smul_apply, smul_eq_mul] <;> ring

omit f in
/-- The weights of the network represent `W`. -/
theorem sum_w (v : Gate St Br Rg → ℝ) (j) : ∑ i, (m.net A th).w j i * v i = m.W A th v j := by
  let T : (Gate St Br Rg → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => m.W A th v j, map_add' := fun u v => W_add u v j, map_smul' := fun r v => W_smul r v j }
  have := LinearMap.pi_apply_eq_sum_univ T v
  change m.W A th v j = _ at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  have e : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    ext k; rw [Pi.single_apply]; simp only [eq_comm]
  rw [e]; rfl

theorem good : (m.net A th).Good where
  lev_lt j := by cases j <;> simp [AM.net, Gate.lev]
  b0 j := by
    have h1 := f.A2; have h2 := f.th0; have h3 := f.mu0
    cases j with
    | mem σ x => exact (f.cc0 x).le
    | ob σ x => exact (f.cc0 x).le
    | loR β i => have := f.lo0 β i; simp only [AM.net, AM.bb]; positivity
    | o β x =>
      cases x with
      | r i => have := (f.a0 β i).le; have := le_max_right (m.c β i) 0; simp only [AM.net, AM.bb]; positivity
      | _ => simp only [AM.net, AM.bb]; positivity
    | _ => simp only [AM.net, AM.bb]; positivity
  w0 j i := f.W_nonneg _ (fun k => by rw [Pi.single_apply]; split_ifs <;> norm_num) j
  φ0 j := by
    rcases j with ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [AM.net, phiG]
  φmem j h := by
    rcases j with ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [AM.net, phiG, Gate.lev]
  reads j i h := by
    by_contra hcon
    refine h (W_zero _ j fun k hk => ?_)
    rw [Pi.single_apply, if_neg]
    rintro rfl; exact hcon hk
  A2 := f.A2

theorem G_eq : (m.net A th).G = m.GG A := by
  have e : (m.net A th).phi (m.net A th).b = Fintype.card St * (4 * A * m.g) := by
    unfold Net.phi
    have := Fintype.sum_of_injective (fun σ : St => (Gate.mem σ .l : Gate St Br Rg))
      (fun σ σ' h => by simpa using h) (fun _ => 4 * A * m.g)
      (fun j => (m.net A th).φ j * (m.net A th).b j) (fun j hj => by
        cases j with
        | mem σ x =>
          cases x with
          | l => exact absurd ⟨σ, rfl⟩ hj
          | _ => simp [AM.net, phiG]
        | _ => simp [AM.net, phiG])
      (fun σ => by simp [AM.net, phiG, AM.bb, AM.cc])
    rw [← this]; simp
  unfold Net.G AM.GG Net.M Net.η
  rw [e]; rfl
end Fits
end real
end Orthant
