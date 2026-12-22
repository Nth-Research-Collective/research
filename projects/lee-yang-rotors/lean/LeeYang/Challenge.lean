import Mathlib

/-!
# Frozen statements

This file imports only Mathlib. It contains the definitions and the statements of all theorems and
corollaries of the paper, and no proofs. `LeeYang/Solution.lean` proves every statement.

* The number of spin components is `D = m + 2`, so `m : ℕ` ranges over all `D ≥ 2`. Index `0` is the
  first component and the indices `i.succ`, `i : Fin (m + 1)`, are the transverse ones.
* `V` is any finite type. A sum over unordered pairs `{x, y}` is written as one half of the sum over
  the ordered pairs `x ≠ y`, with symmetric couplings.
-/

open MvPolynomial MeasureTheory Filter Topology

namespace Challenge

universe u

/-! ### Definitions -/

/-- `Ω = {h ∈ ℂ^D : Re h₁ > |Im h_⊥|}`. -/
def Omega (m : ℕ) : Set (Fin (m + 2) → ℂ) :=
  {h | Real.sqrt (∑ i : Fin (m + 1), (h i.succ).im ^ 2) < (h 0).re}

/-- The unit sphere `S^{D-1}` in `ℝ^D`. -/
abbrev Sph (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1

/-- The uniform probability measure on `S^{D-1}`. -/
noncomputable def sigma (m : ℕ) : Measure (Sph m) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere

/-- The coordinates of a spin. -/
noncomputable def co {m : ℕ} (s : Sph m) (j : Fin (m + 2)) : ℝ :=
  (s : EuclideanSpace ℝ (Fin (m + 2))) j

/-- The coordinates of a spin as complex numbers. -/
noncomputable def cvec {m : ℕ} (s : Sph m) : Fin (m + 2) → ℂ :=
  fun j => ((s : EuclideanSpace ℝ (Fin (m + 2))) j : ℂ)

/-- The bilinear product `h·s = ∑ⱼ hⱼ sⱼ`. -/
def dot {m : ℕ} (h s : Fin (m + 2) → ℂ) : ℂ := ∑ j, h j * s j

/-- The partition function (1.1). -/
noncomputable def Z {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℂ) : ℂ :=
  ∫ s : V → Sph m, Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * dot (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) ∂(Measure.pi fun _ => sigma m)

/-- The coupling `J s₁ s₁' + s_⊥·K s_⊥'`. -/
def aform {m : ℕ} (J : ℝ) (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s s' : Fin (m + 2) → ℂ) : ℂ :=
  J * (s 0 * s' 0) + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), s i.succ * (K i j * s' j.succ)

/-- The partition function with anisotropic couplings. -/
noncomputable def Zan {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (h : V → Fin (m + 2) → ℂ) : ℂ :=
  ∫ s : V → Sph m, Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else aform (J x y) (K x y) (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) ∂(Measure.pi fun _ => sigma m)

/-- The energy in a real field. -/
noncomputable def E {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℝ) (s : V → Sph m) : ℝ :=
  1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * ∑ j, co (s x) j * co (s y) j) +
    ∑ x, ∑ j, h x j * co (s x) j

/-- The expectation `⟨A⟩_h` in a real field. -/
noncomputable def mean {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℝ) (A : (V → Sph m) → ℝ) : ℝ :=
  (∫ s, A s * Real.exp (E J h s) ∂(Measure.pi fun _ => sigma m)) /
    ∫ s, Real.exp (E J h s) ∂(Measure.pi fun _ => sigma m)

/-- The uniform real field `t e₁`. -/
def unif (m : ℕ) (V : Type u) (t : ℝ) : V → Fin (m + 2) → ℝ := fun _ j => if j = 0 then t else 0

/-- The magnetization `M(t) = ∑ₓ ⟨s_{x,1}⟩_t`. -/
noncomputable def M (m : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, mean J (unif m V t) fun s => co (s x) 0

/-- The transverse susceptibility `∑_{x,y} ⟨s_{x,2} s_{y,2}⟩_t`. -/
noncomputable def chiPerp (m : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, ∑ y, mean J (unif m V t) fun s => co (s x) (Fin.succ 0) * co (s y) (Fin.succ 0)

/-- `S = ∑ₓ cₓ s_{x,1}`. -/
noncomputable def S {m : ℕ} {V : Type u} [Fintype V] (c : V → ℝ) (s : V → Sph m) : ℝ :=
  ∑ x, c x * co (s x) 0

/-- The derivative of `log Z` with respect to `h_{x,i}`. -/
noncomputable def dlogZ {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℂ) (x : V) (i : Fin (m + 2)) : ℂ :=
  logDeriv (fun w : ℂ => Z J fun v k => h v k + w * if v = x ∧ k = i then 1 else 0) 0

/-- The second derivative of `log Z` with respect to `h_{x,i}` and `h_{y,j}`. -/
noncomputable def ddlogZ {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℂ) (x : V) (i : Fin (m + 2)) (y : V) (j : Fin (m + 2)) : ℂ :=
  deriv (fun t : ℂ => dlogZ J (fun v k => h v k + t * if v = y ∧ k = j then 1 else 0) x i) 0

/-- The box in `ℤ^ν` with lower corner `a` and side lengths `N`. -/
noncomputable def lbox {ν : ℕ} (a : Fin ν → ℤ) (N : Fin ν → ℕ) : Finset (Fin ν → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (a i) (a i + N i)

/-- The partition function of the finite set `Λ ⊂ ℤ^ν` with couplings `J(x - y)` in the uniform field `h`. -/
noncomputable def ZL {m ν : ℕ} (J : (Fin ν → ℤ) → ℝ) (Λ : Finset (Fin ν → ℤ)) (h : Fin (m + 2) → ℂ) : ℂ :=
  Z (V := Λ) (fun x y => J (x.1 - y.1)) fun _ => h

/-- The point `(X₀(q), X(q)) = (1 + q·q, 1 - q·q, 2q)`; `none` is the index of `X₀`. -/
noncomputable def Xq {m : ℕ} (q : Fin (m + 1) → ℂ) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim (1 + ∑ i, q i ^ 2) (Fin.cons (1 - ∑ i, q i ^ 2) fun i => 2 * q i)

/-- The Lie norm `L(q) = (|q|² + (|q|⁴ - |q·q|²)^{1/2})^{1/2}`. -/
noncomputable def lieNorm {m : ℕ} (q : Fin (m + 1) → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖q i‖ ^ 2 + Real.sqrt ((∑ i, ‖q i‖ ^ 2) ^ 2 - ‖∑ i, q i ^ 2‖ ^ 2))

/-- The Euler operator in `X₁, …, X_D`. -/
noncomputable def euler {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin (m + 2))) ℂ :=
  ∑ j, X (some j) * pderiv (some j) P

/-- The Laplacian `X₀² ∑ⱼ ∂ⱼ² - E² - (D - 2) E` on homogeneous polynomials in `(X₀, X)`. -/
noncomputable def lap {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin (m + 2))) ℂ :=
  X none ^ 2 * ∑ j, pderiv (some j) (pderiv (some j) P) - euler (euler P) - (m : ℂ) • euler P

/-- The value at `x` of `e^{tΔ} P = ∑ₖ tᵏ Δᵏ P / k!`. -/
noncomputable def heat {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (t : ℝ)
    (x : Option (Fin (m + 2)) → ℂ) : ℂ :=
  ∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * eval x (lap^[k] P)

/-- The point `(1, s)` for `s` on the real sphere. -/
noncomputable def onSphere {m : ℕ} (s : Sph m) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 1 fun i => ((s : EuclideanSpace ℝ (Fin (m + 2))) i : ℂ)

/-- The linear form `(1, iv)·s`. -/
noncomputable def gform {m : ℕ} (v : Fin (m + 1) → ℝ) (s : Fin (m + 2) → ℂ) : ℂ :=
  s 0 + ∑ i : Fin (m + 1), Complex.I * v i * s i.succ

/-! ### Statements -/

/-- Theorem 1.1, first part. -/
def Thm_1_1_a : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ h : V → Fin (m + 2) → ℂ, (∀ x, h x ∈ Omega m) → Z J h ≠ 0

/-- Theorem 1.1, second part. -/
def Thm_1_1_b : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ c : V → ℝ, (∀ x, 0 ≤ c x) →
    ∀ e : EuclideanSpace ℝ (Fin (m + 2)), ‖e‖ = 1 → ∀ z : ℂ,
      Z J (fun x j => z * c x * ((e j : ℝ) : ℂ)) = 0 → z.re = 0

/-- Theorem 1.2, first part. The hypothesis on `K` is `|K_{xy} u| ≤ J_{xy} |u|`. -/
def Thm_1_2_a : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
    (∀ x y, K y x = (K x y).transpose) →
    (∀ x y (u : Fin (m + 1) → ℝ), ∑ i, ((K x y).mulVec u) i ^ 2 ≤ J x y ^ 2 * ∑ i, u i ^ 2) →
    ∀ h : V → Fin (m + 2) → ℂ, (∀ x, h x ∈ Omega m) → Zan J K h ≠ 0

/-- Theorem 1.2, second part. -/
def Thm_1_2_b : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
    (∀ x y, K y x = (K x y).transpose) →
    (∀ x y (u : Fin (m + 1) → ℝ), ∑ i, ((K x y).mulVec u) i ^ 2 ≤ J x y ^ 2 * ∑ i, u i ^ 2) →
    ∀ c : V → ℝ, (∀ x, 0 ≤ c x) → ∀ z : ℂ,
      Zan J K (fun x j => z * c x * (if j = 0 then 1 else 0)) = 0 → z.re = 0

/-- Theorem 1.2, the case `∑ᵢ Jⁱ s_{x,i} s_{y,i}` with `J¹ ≥ |Jⁱ|`. -/
def Thm_1_2_c : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → Fin (m + 2) → ℝ),
  (∀ x y i, J x y i = J y x i) → (∀ x y (i : Fin (m + 1)), |J x y i.succ| ≤ J x y 0) →
  (∀ h : V → Fin (m + 2) → ℂ, (∀ x, h x ∈ Omega m) →
    ∫ s : V → Sph m, Complex.exp
      (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else ∑ i, (J x y i : ℂ) * (cvec (s x) i * cvec (s y) i)) +
        ∑ x, dot (h x) (cvec (s x))) ∂(Measure.pi fun _ => sigma m) ≠ 0) ∧
  ∀ c : V → ℝ, (∀ x, 0 ≤ c x) → ∀ z : ℂ,
    ∫ s : V → Sph m, Complex.exp
      (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else ∑ i, (J x y i : ℂ) * (cvec (s x) i * cvec (s y) i)) +
        ∑ x, z * c x * cvec (s x) 0) ∂(Measure.pi fun _ => sigma m) = 0 → z.re = 0

/-- Theorem 1.3. -/
def Thm_1_3 : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ lam b : V → ℝ, (∀ x, 0 < lam x) →
    ∀ h : V → Fin (m + 2) → ℂ, (∀ x, h x ∈ Omega m) →
      ∫ φ : V → EuclideanSpace ℝ (Fin (m + 2)), Complex.exp
        (((-∑ x, (lam x * ‖φ x‖ ^ 4 + b x * ‖φ x‖ ^ 2) +
          1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * ∑ j, φ x j * φ y j) : ℝ) : ℂ) +
          ∑ x, ∑ j, h x j * φ x j) ≠ 0

/-- Corollary 1.4(a). -/
def Cor_1_4_a : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) →
    AntitoneOn (fun t => M m J t / t) (Set.Ioi 0) ∧
    ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (M m J) t ∧ deriv (M m J) t ≤ chiPerp m J t ∧ chiPerp m J t = M m J t / t

/-- Corollary 1.4(b). -/
def Cor_1_4_b : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ c : V → ℝ, (∀ x, 0 ≤ c x) → ∀ n : ℕ, 1 ≤ n →
    0 ≤ (-1) ^ (n - 1) * iteratedDeriv (2 * n) (fun t : ℝ => Real.log
      (mean J (fun _ _ => 0) fun s : V → Sph m => Real.exp (t * S c s))) 0 ∧
    mean J (fun _ _ => 0) (fun s : V → Sph m => S c s ^ (2 * n)) ≤
      (Nat.doubleFactorial (2 * n - 1)) * mean J (fun _ _ => 0) (fun s : V → Sph m => S c s ^ 2) ^ n

/-- Corollary 1.4(c). `L Λ` is the logarithm of `Z_Λ` that is real for real fields. -/
def Cor_1_4_c : Prop := ∀ (m ν : ℕ) (J : (Fin ν → ℤ) → ℝ), (∀ x, J (-x) = J x) → (∀ x, 0 ≤ J x) →
  Summable J → ∃ (L : Finset (Fin ν → ℤ) → (Fin (m + 2) → ℂ) → ℂ) (p : (Fin (m + 2) → ℂ) → ℂ),
    (∀ Λ, DifferentiableOn ℂ (L Λ) (Omega m) ∧ (∀ h ∈ Omega m, Complex.exp (L Λ h) = ZL J Λ h) ∧
      ∀ e : Fin (m + 2) → ℝ, 0 < e 0 → (L Λ fun j => (e j : ℂ)).im = 0) ∧
    DifferentiableOn ℂ p (Omega m) ∧
    (∀ {ι : Type} (l : Filter ι) (a : ι → Fin ν → ℤ) (N : ι → Fin ν → ℕ),
      (∀ i, Tendsto (fun n => N n i) l atTop) →
      TendstoLocallyUniformlyOn (fun n h => L (lbox (a n) (N n)) h / ((lbox (a n) (N n)).card : ℂ)) p l (Omega m)) ∧
    ∃ q : ℝ → ℝ, AnalyticOnNhd ℝ q (Set.Ioi 0) ∧
      ∀ {ι : Type} (l : Filter ι) (a : ι → Fin ν → ℤ) (N : ι → Fin ν → ℕ),
        (∀ i, Tendsto (fun n => N n i) l atTop) → ∀ e : EuclideanSpace ℝ (Fin (m + 2)), e ≠ 0 →
          Tendsto (fun n => Real.log (ZL J (lbox (a n) (N n)) fun j => ((e j : ℝ) : ℂ)).re /
            (lbox (a n) (N n)).card) l (𝓝 (q ‖e‖))

/-- Corollary 1.5(a). -/
def Cor_1_5_a : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ h : V → Fin (m + 2) → ℂ, (∀ x, h x ∈ Omega m) →
    ∀ x, dlogZ J h x ∈ closure (Omega m)

/-- Corollary 1.5(b). -/
def Cor_1_5_b : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) →
    ∀ (h : V → EuclideanSpace ℝ (Fin (m + 2))) (e : EuclideanSpace ℝ (Fin (m + 2))), ‖e‖ = 1 →
      (∀ x, inner ℝ (h x) e = 0) → ∀ (x y : V) (a b : EuclideanSpace ℝ (Fin (m + 2))), ‖a‖ = 1 → ‖b‖ = 1 →
        |mean J (fun x j => h x j) (fun s => (∑ j, a j * co (s x) j) * ∑ j, b j * co (s y) j) -
          mean J (fun x j => h x j) (fun s => ∑ j, a j * co (s x) j) *
            mean J (fun x j => h x j) fun s => ∑ j, b j * co (s y) j| ≤
        mean J (fun x j => h x j) fun s => (∑ j, e j * co (s x) j) * ∑ j, e j * co (s y) j

/-- Corollary 1.5(c). `n` is any integer with `n ≤ d(x, y)`; the distance may be infinite. -/
def Cor_1_5_c : Prop := ∀ (m : ℕ) (K : ℝ) (C : Set ℂ), IsCompact C → C ⊆ {z | 0 < z.re} →
  ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
    (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → (∀ x, ∑ y ∈ Finset.univ.erase x, J x y ≤ K) →
      ∀ z ∈ C, ∀ (x y : V) (i j : Fin (m + 2)) (n : ℕ),
        (n : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < J x y).edist x y →
          ‖ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j‖ ≤ A * Real.exp (-μ * n)

/-- Theorem 3.1. -/
def Thm_3_1 : Prop := ∀ (m N : ℕ) (P : MvPolynomial (Option (Fin (m + 2))) ℂ), P.IsHomogeneous N →
  (∀ q : Fin (m + 1) → ℂ, lieNorm q ≤ 1 → eval (Xq q) P ≠ 0) →
    ∀ t : ℝ, 0 ≤ t → ∀ q : Fin (m + 1) → ℂ, lieNorm q < 1 → heat P t (Xq q) ≠ 0

/-- Theorem 4.1. -/
def Thm_4_1 : Prop := ∀ (m N : ℕ) (P : MvPolynomial (Option (Fin (m + 2))) ℂ), P.IsHomogeneous N →
  (∀ q : Fin (m + 1) → ℂ, lieNorm q ≤ 1 → eval (Xq q) P ≠ 0) →
    ∫ s : Sph m, eval (onSphere s) P ∂(sigma m) ≠ 0

/-- Theorem 5.1. -/
def Thm_5_1 : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (B S : Type u) [Fintype B] [Fintype S]
  (a b : B → V) (ε : B → ℝ), (∀ e, 0 ≤ ε e) → (∀ e, ε e ≤ 1) →
  ∀ R : B → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, (∀ e, (R e).transpose * R e = 1) →
  ∀ (k : B → ℕ) (x : S → V) (v : S → Fin (m + 1) → ℝ), (∀ j, ∑ i, v j i ^ 2 ≤ 1) →
  ∀ (l : S → ℕ) (ζ : S → ℂ), (∀ j, 0 < (ζ j).re) →
    ∫ s : V → Sph m, (∏ e, (1 + ε e * aform 1 (R e) (cvec (s (a e))) (cvec (s (b e)))) ^ k e) *
      ∏ j, (1 + ζ j * gform (v j) (cvec (s (x j)))) ^ l j ∂(Measure.pi fun _ => sigma m) ≠ 0

/-- Corollary 5.2. -/
def Cor_5_2 : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (B : Type u) [Fintype B]
  (a b : B → V) (ε : B → ℝ), (∀ e, 0 ≤ ε e) → (∀ e, ε e ≤ 1) →
  ∀ (k : B → ℕ) (c : V → ℝ), (∀ x, 0 ≤ c x) → ∀ (l : V → ℕ) (z : ℂ),
    ∫ s : V → Sph m, (∏ e, (1 + ε e * dot (cvec (s (a e))) (cvec (s (b e)))) ^ k e) *
      ∏ x, (1 + z * c x * cvec (s x) 0) ^ l x ∂(Measure.pi fun _ => sigma m) = 0 → z.re = 0

/-- All theorems and corollaries of the paper. -/
def frozen : Prop :=
  Thm_1_1_a.{u} ∧ Thm_1_1_b.{u} ∧ Thm_1_2_a.{u} ∧ Thm_1_2_b.{u} ∧ Thm_1_2_c.{u} ∧ Thm_1_3.{u} ∧
  Cor_1_4_a.{u} ∧ Cor_1_4_b.{u} ∧ Cor_1_4_c ∧ Cor_1_5_a.{u} ∧ Cor_1_5_b.{u} ∧ Cor_1_5_c.{u} ∧
  Thm_3_1 ∧ Thm_4_1 ∧ Thm_5_1.{u} ∧ Cor_5_2.{u}

end Challenge
