import Orthant.Refl
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The reflection problem of a network (Section 2 of the paper), with `m = 8` levels -/

namespace Orthant
open Finset

/-- The coordinates: clock, timers `T 0, …, T 23` (called `T_1, …, T_24` in the paper), sensors, stores, backlog. -/
inductive Crd (ι : Type) where
  | C0 | C1 | C2
  | T (k : Fin 24)
  | z (j : ι)
  | s (j : ι)
  | c
  deriving DecidableEq, Fintype

/-- A network with gates `ι`; memory is level `0`. -/
structure Net (𝕜 ι : Type) where
  lev : ι → ℕ
  b : ι → 𝕜
  w : ι → ι → 𝕜
  φ : ι → 𝕜
  A : 𝕜

/-- Indices of the intervals `up_p`, `dn_p`, `rs_p` in the order of the paper. -/
def upI (p : ℕ) : ℕ := if p = 0 then 21 else if p = 1 then 0 else 2 * p - 1
def dnI (p : ℕ) : ℕ := if p = 0 then 22 else if p = 1 then 1 else 2 * p
def rsI (p : ℕ) : ℕ := if p = 0 then 2 else if p = 7 then 23 else 14 + p

namespace Net
variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι] (n : Net 𝕜 ι)

def bS : 𝕜 := ∑ j, n.b j
def wS : 𝕜 := ∑ j, ∑ i, n.w j i
def φS : 𝕜 := ∑ j, n.φ j
def M : 𝕜 := (n.A - 3 / 5) / (n.A - 1)
def η : 𝕜 := (n.A - 1) / (10 * (n.A - 3 / 5))
def Q : 𝕜 := 2 + 2 * n.bS
def lam : 𝕜 := n.Q + n.bS + 2
def Lb : 𝕜 := ∑ j, (n.lam + n.b j)
def om : 𝕜 := 2 * (n.wS + 1) * (1 + n.Lb)
def D : 𝕜 := n.Q + n.lam + 2 + n.om * n.Lb
def Mc : 𝕜 := 25 * (n.η + n.φS * (n.D * n.wS + 2 * n.D + n.lam + 2 * n.bS))
def B : 𝕜 := 2500 * (1 + n.M * n.Mc)

/-- The regulators `q_0 = h_2`, `q_1, …, q_24` as functions of the vector of regulators. -/
def qq (Y : Crd ι → 𝕜) (k : ℕ) : 𝕜 :=
  if k = 0 then Y .C2 else if h : k - 1 < 24 then Y (.T ⟨k - 1, h⟩) else 0
def sig (Y : Crd ι → 𝕜) (k : ℕ) : 𝕜 := 25 * (qq Y k - qq Y (k + 1))

/-- The complete row of the store `j`. -/
def ds (Y : Crd ι → 𝕜) (j : ι) : 𝕜 := Y (.z j) + Y (.s j) - n.D * sig Y (rsI (n.lev j))

/-- Row `i` of the reflection matrix, applied to `Y`. -/
def row (Y : Crd ι → 𝕜) : Crd ι → 𝕜
  | .C0 => Y .C0 + (1 + n.B) * Y .C1
  | .C1 => Y .C1 + (1 + 1 / (2 * n.B)) * Y .C2 + n.M / n.B * Y .c
  | .C2 => Y .C2 + 2 * Y .C0
  | .T k => Y (.T k) + ((k : ℕ) + 1) / 25 * n.B * Y .C1 - Y .C2
  | .s j => n.ds Y j
  | .z j => Y (.z j) + ∑ i, n.w j i * n.ds Y i - n.lam * sig Y (rsI (n.lev j))
      - n.b j * (sig Y (upI (n.lev j)) - sig Y (dnI (n.lev j)))
  | .c => Y .c - ∑ j, n.φ j * n.ds Y j - n.η * sig Y (rsI 7)

/-- The drift. -/
def drift : Crd ι → 𝕜
  | .C0 => -1
  | .C1 => -1
  | .C2 => -1
  | _ => 0

/-- The conditions on a network. -/
structure Good (n : Net ℝ ι) : Prop where
  lev_lt : ∀ j, n.lev j < 8
  b0 : ∀ j, 0 ≤ n.b j
  w0 : ∀ j i, 0 ≤ n.w j i
  φ0 : ∀ j, 0 ≤ n.φ j
  φmem : ∀ j, n.φ j ≠ 0 → n.lev j = 0
  reads : ∀ j i, n.w j i ≠ 0 → (n.lev j = 0 ∧ n.lev i = 7) ∨ (n.lev j = 1 ∧ n.lev i = 0) ∨
    (2 ≤ n.lev j ∧ 1 ≤ n.lev i ∧ n.lev i < n.lev j)
  A2 : 2 ≤ n.A

end Net

/-- A solution of the reflection problem of a network, driven by drift and `N`. -/
structure Sol {ι : Type} [Fintype ι] (n : Net ℝ ι) (X Y N : Crd ι → ℝ → ℝ) : Prop where
  eq : ∀ i t, 0 ≤ t → X i t = X i 0 + Net.drift i * t + N i t + n.row (fun k => Y k t) i
  nonneg : ∀ i t, 0 ≤ t → 0 ≤ X i t
  contX : ∀ i, ContinuousOn (X i) (Set.Ici 0)
  contY : ∀ i, ContinuousOn (Y i) (Set.Ici 0)
  zero : ∀ i, Y i 0 = 0
  mono : ∀ i s t, 0 ≤ s → s ≤ t → Y i s ≤ Y i t
  flat : ∀ i s t, 0 ≤ s → s ≤ t → (∀ u ∈ Set.Icc s t, 0 < X i u) → Y i t = Y i s

section constants
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} (g : n.Good)
include g
open Net

theorem Net.Good.bS0 : 0 ≤ n.bS := sum_nonneg fun j _ => g.b0 j
theorem Net.Good.b_le (j : ι) : n.b j ≤ n.bS := single_le_sum (fun j _ => g.b0 j) (mem_univ j)
theorem Net.Good.wS0 : 0 ≤ n.wS := sum_nonneg fun j _ => sum_nonneg fun i _ => g.w0 j i
theorem Net.Good.w_le (j : ι) : ∑ i, n.w j i ≤ n.wS :=
  single_le_sum (f := fun j => ∑ i, n.w j i) (fun j _ => sum_nonneg fun i _ => g.w0 j i) (mem_univ j)
theorem Net.Good.φS0 : 0 ≤ n.φS := sum_nonneg fun j _ => g.φ0 j
theorem Net.Good.Mpos : 1 ≤ n.M := by
  have := g.A2; unfold Net.M; rw [le_div_iff₀ (by linarith)]; linarith
theorem Net.Good.ηpos : 0 < n.η := by
  have := g.A2; unfold Net.η; exact div_pos (by linarith) (by linarith)
theorem Net.Good.Mη : n.M * n.η = 1 / 10 := by
  have := g.A2; unfold Net.M Net.η
  rw [div_mul_div_comm, div_eq_div_iff (by nlinarith) (by norm_num)]; ring
theorem Net.Good.MA : n.M * (n.A - 1) = n.A - 3 / 5 := by
  have := g.A2; unfold Net.M
  have h1 : n.A - 1 ≠ 0 := by linarith
  field_simp
theorem Net.Good.Q2 : 2 ≤ n.Q := by have := g.bS0; unfold Net.Q; linarith
theorem Net.Good.lam2 : n.Q + n.bS + 2 ≤ n.lam := le_rfl
theorem Net.Good.Lb0 : 0 ≤ n.Lb :=
  sum_nonneg fun j _ => by have := g.b0 j; have := g.Q2; have := g.bS0; have := g.lam2; linarith
theorem Net.Good.Lb_le (j : ι) : n.lam + n.b j ≤ n.Lb :=
  single_le_sum (f := fun j => n.lam + n.b j) (fun j _ => by
    have := g.b0 j; have := g.Q2; have := g.bS0; have := g.lam2; linarith) (mem_univ j)
theorem Net.Good.om2 : 2 ≤ n.om := by
  have := g.wS0; have := g.Lb0; unfold Net.om; nlinarith [mul_nonneg g.wS0 g.Lb0]
theorem Net.Good.D_ge : n.Q + n.lam + 2 + n.om * n.Lb ≤ n.D := le_rfl
theorem Net.Good.D_ge' : n.Q + n.lam + 2 ≤ n.D := by
  have := mul_nonneg (by linarith [g.om2] : 0 ≤ n.om) g.Lb0; unfold Net.D; linarith
theorem Net.Good.lam0 : 0 < n.lam := by linarith [g.lam2, g.Q2, g.bS0]
theorem Net.Good.D0 : 0 < n.D := by linarith [g.D_ge', g.lam0, g.Q2]
theorem Net.Good.Mc0 : 0 ≤ n.Mc := by
  have := g.ηpos; have := g.φS0; have := g.D0; have := g.wS0; have := g.lam0; have := g.bS0
  unfold Net.Mc; positivity
theorem Net.Good.B_ge : 2500 ≤ n.B := by
  have := mul_nonneg (by linarith [g.Mpos] : 0 ≤ n.M) g.Mc0; unfold Net.B; linarith
theorem Net.Good.B0 : 0 < n.B := by linarith [g.B_ge]
end constants

namespace Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y N : Crd ι → ℝ → ℝ} (h : Sol n X Y N)

/-- The regulators `q_k` as functions of time. -/
noncomputable def q (Y : Crd ι → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := Net.qq (fun i => Y i t) k
/-- The signals as functions of time. -/
noncomputable def sg (Y : Crd ι → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := Net.sig (fun i => Y i t) k
/-- The quantity `E_j` of Section 4.3. -/
noncomputable def E (n : Net ℝ ι) (X : Crd ι → ℝ → ℝ) (j : ι) (t : ℝ) : ℝ := X (.z j) t - ∑ i, n.w j i * X (.s i) t

omit [Fintype ι] in
theorem sg_def (k : ℕ) (t : ℝ) : sg Y k t = 25 * (q Y k t - q Y (k + 1) t) := rfl

include h

/-- The input of coordinate `i`. -/
theorem refl (i : Crd ι) :
    Refl (X i) (fun t => Net.drift i * t + N i t + n.row (fun k => Y k t) i - Y i t) (Y i) where
  eq s t hs hst := by
    have h1 := h.eq i s hs; have h2 := h.eq i t (hs.trans hst); linarith
  nonneg := h.nonneg i
  contx := h.contX i
  conty := h.contY i
  mono := h.mono i
  flat := h.flat i

theorem eC0 {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : X .C0 t - X .C0 s =
    -(t - s) + (N .C0 t - N .C0 s) + (Y .C0 t - Y .C0 s) + (1 + n.B) * (Y .C1 t - Y .C1 s) := by
  have h1 := h.eq .C0 s hs; have h2 := h.eq .C0 t (hs.trans hst)
  simp only [Net.drift, Net.row] at h1 h2; linarith
theorem eC1 {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : X .C1 t - X .C1 s =
    -(t - s) + (N .C1 t - N .C1 s) + (Y .C1 t - Y .C1 s) + (1 + 1 / (2 * n.B)) * (Y .C2 t - Y .C2 s)
      + n.M / n.B * (Y .c t - Y .c s) := by
  have h1 := h.eq .C1 s hs; have h2 := h.eq .C1 t (hs.trans hst)
  simp only [Net.drift, Net.row] at h1 h2; linarith
theorem eC2 {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : X .C2 t - X .C2 s =
    -(t - s) + (N .C2 t - N .C2 s) + (Y .C2 t - Y .C2 s) + 2 * (Y .C0 t - Y .C0 s) := by
  have h1 := h.eq .C2 s hs; have h2 := h.eq .C2 t (hs.trans hst)
  simp only [Net.drift, Net.row] at h1 h2; linarith
theorem eT (k : Fin 24) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : X (.T k) t - X (.T k) s =
    (N (.T k) t - N (.T k) s) + (Y (.T k) t - Y (.T k) s)
      + ((k : ℕ) + 1) / 25 * n.B * (Y .C1 t - Y .C1 s) - (Y .C2 t - Y .C2 s) := by
  have h1 := h.eq (.T k) s hs; have h2 := h.eq (.T k) t (hs.trans hst)
  simp only [Net.drift, Net.row] at h1 h2; linarith
theorem es (j : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : X (.s j) t - X (.s j) s =
    (N (.s j) t - N (.s j) s) + (Y (.z j) t - Y (.z j) s) + (Y (.s j) t - Y (.s j) s)
      - n.D * (sg Y (rsI (n.lev j)) t - sg Y (rsI (n.lev j)) s) := by
  have h1 := h.eq (.s j) s hs; have h2 := h.eq (.s j) t (hs.trans hst)
  simp only [Net.drift, Net.row, Net.ds] at h1 h2; simp only [sg]; linarith
theorem ez (j : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : X (.z j) t - X (.z j) s =
    (N (.z j) t - N (.z j) s) + (Y (.z j) t - Y (.z j) s)
      + ∑ i, n.w j i * ((X (.s i) t - X (.s i) s) - (N (.s i) t - N (.s i) s))
      - n.lam * (sg Y (rsI (n.lev j)) t - sg Y (rsI (n.lev j)) s)
      - n.b j * ((sg Y (upI (n.lev j)) t - sg Y (upI (n.lev j)) s)
        - (sg Y (dnI (n.lev j)) t - sg Y (dnI (n.lev j)) s)) := by
  have h1 := h.eq (.z j) s hs; have h2 := h.eq (.z j) t (hs.trans hst)
  have h3 : ∑ i, n.w j i * ((X (.s i) t - X (.s i) s) - (N (.s i) t - N (.s i) s)) =
      ∑ i, n.w j i * n.ds (fun k => Y k t) i - ∑ i, n.w j i * n.ds (fun k => Y k s) i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [h.es i hs hst]; simp only [Net.ds, sg]; ring
  simp only [Net.drift, Net.row] at h1 h2; rw [h3]; simp only [sg]; linarith
theorem ec {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : X .c t - X .c s =
    (N .c t - N .c s) + (Y .c t - Y .c s)
      - ∑ j, n.φ j * ((X (.s j) t - X (.s j) s) - (N (.s j) t - N (.s j) s))
      - n.η * (sg Y (rsI 7) t - sg Y (rsI 7) s) := by
  have h1 := h.eq .c s hs; have h2 := h.eq .c t (hs.trans hst)
  have h3 : ∑ j, n.φ j * ((X (.s j) t - X (.s j) s) - (N (.s j) t - N (.s j) s)) =
      ∑ j, n.φ j * n.ds (fun k => Y k t) j - ∑ j, n.φ j * n.ds (fun k => Y k s) j := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [h.es i hs hst]; simp only [Net.ds, sg]; ring
  simp only [Net.drift, Net.row] at h1 h2; rw [h3]; simp only [sg]; linarith
/-- `E_j` changes only by its own regulator and its own signals. -/
theorem eE (j : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : E n X j t - E n X j s =
    (N (.z j) t - N (.z j) s) - ∑ i, n.w j i * (N (.s i) t - N (.s i) s) + (Y (.z j) t - Y (.z j) s)
      - n.lam * (sg Y (rsI (n.lev j)) t - sg Y (rsI (n.lev j)) s)
      - n.b j * ((sg Y (upI (n.lev j)) t - sg Y (upI (n.lev j)) s)
        - (sg Y (dnI (n.lev j)) t - sg Y (dnI (n.lev j)) s)) := by
  have h1 := h.ez j hs hst
  have h2 : ∑ i, n.w j i * ((X (.s i) t - X (.s i) s) - (N (.s i) t - N (.s i) s)) =
      ∑ i, n.w j i * X (.s i) t - ∑ i, n.w j i * X (.s i) s
        - ∑ i, n.w j i * (N (.s i) t - N (.s i) s) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  unfold E; linarith

end Sol
end Orthant
