import Mathlib

/-!
# Statements

This file imports only Mathlib. It contains the definitions and the statements of all theorems,
corollaries and lemmas of the paper and of the remarks in Section 7, and no proofs.
`LeeYang/Solution.lean` proves every statement.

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
def theoremStatements : Prop :=
  Thm_1_1_a.{u} ∧ Thm_1_1_b.{u} ∧ Thm_1_2_a.{u} ∧ Thm_1_2_b.{u} ∧ Thm_1_2_c.{u} ∧ Thm_1_3.{u} ∧
  Cor_1_4_a.{u} ∧ Cor_1_4_b.{u} ∧ Cor_1_4_c ∧ Cor_1_5_a.{u} ∧ Cor_1_5_b.{u} ∧ Cor_1_5_c.{u} ∧
  Thm_3_1 ∧ Thm_4_1 ∧ Thm_5_1.{u} ∧ Cor_5_2.{u}

/-! ### Definitions for the lemmas -/

/-- `𝒦 = {(1, iv) : v ∈ ℝ^{D-1}, |v| ≤ 1}`. -/
def Kset (m : ℕ) : Set (Fin (m + 2) → ℂ) :=
  {g | ∃ v : Fin (m + 1) → ℝ, Real.sqrt (∑ i, v i ^ 2) ≤ 1 ∧ g = Fin.cons 1 fun i => Complex.I * v i}

/-- The action of `diag(1, R)` on `ℂ^D`. -/
def rotT {m : ℕ} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (h : Fin (m + 2) → ℂ) : Fin (m + 2) → ℂ :=
  Fin.cons (h 0) fun i => ∑ j, (R i j : ℂ) * h j.succ

/-- `𝒟 = 𝒮 ∩ Ω` with `𝒮 = {s ∈ ℂ^D : s·s = 1}`. -/
def Dom (m : ℕ) : Set (Fin (m + 2) → ℂ) := {s | dot s s = 1} ∩ Omega m

/-- `s(q) = X(q) / X₀(q)`. -/
noncomputable def sOf {m : ℕ} (q : Fin (m + 1) → ℂ) : Fin (m + 2) → ℂ :=
  fun j => Xq q (some j) / Xq q none

/-- The function `p(q) = P(X₀(q), X(q))` on `ℂ^d`, `d = D - 1 = m + 1`. -/
noncomputable def pfun {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) : (Fin (m + 1) → ℂ) → ℂ :=
  fun q => eval (Xq q) P

/-- The space `𝒫_N`: the functions `pfun P` with `P` homogeneous of degree `N`. -/
noncomputable def PN (m N : ℕ) : Submodule ℂ ((Fin (m + 1) → ℂ) → ℂ) :=
  (homogeneousSubmodule (Option (Fin (m + 2))) ℂ N).map
    (LinearMap.pi fun q : Fin (m + 1) → ℂ => (aeval (Xq q) : _ →ₐ[ℂ] ℂ).toLinearMap)

/-- The gradient `∇p(q)`. -/
noncomputable def grad {d : ℕ} (p : (Fin d → ℂ) → ℂ) (q : Fin d → ℂ) : Fin d → ℂ :=
  fun i => fderiv ℂ p q (Pi.single i 1)

/-- `Δ` is the operator on `𝒫_N` that `lap` defines. -/
def IsLap {m N : ℕ} (Δ : PN m N →ₗ[ℂ] PN m N) : Prop :=
  ∀ P : MvPolynomial (Option (Fin (m + 2))) ℂ, P.IsHomogeneous N → ∀ p : PN m N,
    (p : (Fin (m + 1) → ℂ) → ℂ) = pfun P → (Δ p : (Fin (m + 1) → ℂ) → ℂ) = pfun (lap P)

/-- `e^{tA} p = ∑ₖ tᵏ Aᵏ p / k!`. The sum is in `𝒫_N`, with pointwise convergence of functions. -/
noncomputable def expo {m N : ℕ} (A : PN m N →ₗ[ℂ] PN m N) (t : ℝ) (p : PN m N) : PN m N :=
  ∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (A ^ k) p

/-- `Θ` generates the dilations `(e^{τΘ} p)(q) = p(e^{-τ} q)`. -/
def IsDil {m N : ℕ} (Θ : PN m N →ₗ[ℂ] PN m N) : Prop :=
  ∀ (τ : ℝ) (p : PN m N) (q : Fin (m + 1) → ℂ),
    (expo Θ τ p : (Fin (m + 1) → ℂ) → ℂ) q = (p : (Fin (m + 1) → ℂ) → ℂ) ((Real.exp (-τ) : ℂ) • q)

/-- For no `t` does `p_t = e^{tA} p₀` have a degenerate zero. -/
def Generic {m N : ℕ} (A : PN m N →ₗ[ℂ] PN m N) (p₀ : PN m N) : Prop :=
  ∀ t : ℝ, ¬∃ q, (expo A t p₀ : (Fin (m + 1) → ℂ) → ℂ) q = 0 ∧
    grad (expo A t p₀ : (Fin (m + 1) → ℂ) → ℂ) q = 0

/-- The Lorentzian form `⟨x, y⟩ = -x₀ y₀ + ∑ⱼ xⱼ yⱼ`. -/
def lor {R : Type} [CommRing R] {m : ℕ} (x y : Fin (m + 2) → R) : R :=
  -(x 0 * y 0) + ∑ i : Fin (m + 1), x i.succ * y i.succ

/-- `ι(ξ) = (-i ξ₀, ξ₁, …)`. -/
def iota {m : ℕ} (ξ : Fin (m + 2) → ℂ) : Fin (m + 2) → ℂ :=
  Fin.cons (-Complex.I * ξ 0) fun i => ξ i.succ

/-- A real vector as a complex one. -/
def cx {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun j => (x j : ℂ)

/-- The open light cone `V₊ = {y : y₀ > |(y₁, …)|}`. -/
def Vplus (m : ℕ) : Set (Fin (m + 2) → ℝ) := {y | Real.sqrt (∑ i : Fin (m + 1), y i.succ ^ 2) < y 0}

/-- The flat tube `T + i T₊` with `T = σ^⊥` and `T₊ = T ∩ V₊`. -/
def flatTube {m : ℕ} (σ : Fin (m + 2) → ℝ) : Set (Fin (m + 2) → ℂ) :=
  {v | lor (fun j => (v j).re) σ = 0 ∧ lor (fun j => (v j).im) σ = 0 ∧ (fun j => (v j).im) ∈ Vplus m}

/-- `Y₀(v) = 1 + κ`, `κ = ⟨v, v⟩ / 4`. -/
noncomputable def Y₀ {m : ℕ} (v : Fin (m + 2) → ℂ) : ℂ := 1 + lor v v / 4

/-- `Y(v) = ι((1 - κ) σ + v)`. -/
noncomputable def Y {m : ℕ} (σ : Fin (m + 2) → ℝ) (v : Fin (m + 2) → ℂ) : Fin (m + 2) → ℂ :=
  iota ((1 - lor v v / 4) • cx σ + v)

/-- The function `g(v) = P(Y₀(v), Y(v))`. -/
noncomputable def gfun {m : ℕ} (σ : Fin (m + 2) → ℝ) (P : MvPolynomial (Option (Fin (m + 2))) ℂ)
    (v : Fin (m + 2) → ℂ) : ℂ := eval (fun o => o.elim (Y₀ v) (Y σ v)) P

/-- `e₀, …, e_{D-2}` is an orthonormal basis of `T = σ^⊥` with `e₀ ∈ T₊` and `⟨e₀, e₀⟩ = -1`. -/
def IsBasis {m : ℕ} (σ : Fin (m + 2) → ℝ) (e : Fin (m + 1) → Fin (m + 2) → ℝ) : Prop :=
  (∀ a, lor (e a) σ = 0) ∧ (∀ a b, lor (e a) (e b) = if a = b then (if a = 0 then -1 else 1) else 0) ∧
    e 0 ∈ Vplus m

/-- The derivative `dg(v)[w]`. -/
noncomputable def ddir {n : ℕ} (g : (Fin n → ℂ) → ℂ) (v w : Fin n → ℂ) : ℂ :=
  deriv (fun t : ℂ => g (v + t • w)) 0

/-- The wave operator `□ = -∂₀² + ∑_{j ≥ 1} ∂ⱼ²`, where `∂ₐ` is the derivative along `eₐ`. -/
noncomputable def wave {m : ℕ} (e : Fin (m + 1) → Fin (m + 2) → ℝ) (g : (Fin (m + 2) → ℂ) → ℂ)
    (v : Fin (m + 2) → ℂ) : ℂ :=
  -iteratedDeriv 2 (fun t : ℂ => g (v + t • cx (e 0))) 0 +
    ∑ j : Fin m, iteratedDeriv 2 (fun t : ℂ => g (v + t • cx (e j.succ))) 0

/-! ### Statements of the lemmas -/

/-- Lemma 2.1. -/
def Lem_2_1 : Prop := ∀ m : ℕ,
  (IsOpen (Omega m) ∧ Convex ℝ (Omega m) ∧ (∀ h ∈ Omega m, ∀ c : ℝ, 0 < c → c • h ∈ Omega m) ∧
    ∀ R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, R.transpose * R = 1 → rotT R '' Omega m = Omega m) ∧
  (∀ h ∈ Omega m, ∀ g ∈ Kset m, 0 < (dot g h).re) ∧
  (∀ h ∈ Omega m, ¬∃ r : ℝ, r ≤ 0 ∧ dot h h = r) ∧
  ∀ h ∈ Omega m, ∃ (n : ℕ) (ζ : Fin n → ℂ) (g : Fin n → Fin (m + 2) → ℂ),
    (∀ j, g j ∈ Kset m) ∧ (∀ j, 0 < (ζ j).re) ∧ h = ∑ j, ζ j • g j

/-- Lemma 2.2. -/
def Lem_2_2 : Prop := ∀ m : ℕ, ∀ s ∈ Dom m, ∀ s' ∈ Dom m,
  (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → 1 + ε * dot s s' ≠ 0) ∧
  ∀ ζ : ℂ, 0 < ζ.re → ∀ g ∈ Kset m, 1 + ζ * dot g s ≠ 0

/-- Lemma 2.3. The inverse map `s ↦ s_⊥ / (1 + s₁)` is holomorphic on the open set `{s₁ ≠ -1}` of
`ℂ^D`, which contains `𝒟`. -/
def Lem_2_3 : Prop := ∀ m : ℕ,
  ((∀ q : Fin (m + 1) → ℂ, lieNorm q < 1 → Xq q none ≠ 0) ∧
    Set.BijOn sOf {q : Fin (m + 1) → ℂ | lieNorm q < 1} (Dom m) ∧
    DifferentiableOn ℂ sOf {q : Fin (m + 1) → ℂ | lieNorm q < 1} ∧
    (∀ s ∈ Dom m, 1 + s 0 ≠ 0) ∧
    DifferentiableOn ℂ (fun (s : Fin (m + 2) → ℂ) (i : Fin (m + 1)) => s i.succ / (1 + s 0)) {s | 1 + s 0 ≠ 0} ∧
    ∀ q : Fin (m + 1) → ℂ, lieNorm q < 1 → (fun i : Fin (m + 1) => sOf q i.succ / (1 + sOf q 0)) = q) ∧
  ∀ q : Fin (m + 1) → ℂ, lieNorm q = 1 → Xq q none ≠ 0 →
    (sOf q 0).re = Real.sqrt (∑ i : Fin (m + 1), (sOf q i.succ).im ^ 2)

/-- Lemma 2.4. -/
def Lem_2_4 : Prop := ∀ m N : ℕ,
  ((fun _ => 1) ∈ PN m N ∧
    (1 ≤ N → (∀ i, (fun q => q i) ∈ PN m N) ∧
      ∀ q : Fin (m + 1) → ℂ, ∃ j : PN m N →ₗ[ℂ] ℂ × (Fin (m + 1) → ℂ),
        (∀ p : PN m N, j p = ((p : (Fin (m + 1) → ℂ) → ℂ) q, grad (p : (Fin (m + 1) → ℂ) → ℂ) q)) ∧
        Function.Surjective j)) ∧
  ∀ p ∈ PN m N, ∀ c : ℂ, (fun q => p (c • q)) ∈ PN m N

/-- Lemma 2.5. In (b) the mean of `P` is `c` for every decomposition of the stated form. -/
def Lem_2_5 : Prop := ∀ m N : ℕ,
  ((∀ P : MvPolynomial (Option (Fin (m + 2))) ℂ, P.IsHomogeneous N →
      (∀ x, ∑ j, x (some j) ^ 2 = x none ^ 2 → eval x P = 0) →
      ∀ x, ∑ j, x (some j) ^ 2 = x none ^ 2 → eval x (lap P) = 0) ∧
    ∃! Δ : PN m N →ₗ[ℂ] PN m N, IsLap Δ) ∧
  (1 ≤ N →
    lap (X none ^ N : MvPolynomial (Option (Fin (m + 2))) ℂ) = 0 ∧
    (∀ a : Fin (m + 2) → ℂ, lap (X none ^ (N - 1) * ∑ j, C (a j) * X (some j)) =
      -((m + 1 : ℂ) • (X none ^ (N - 1) * ∑ j, C (a j) * X (some j)))) ∧
    ∀ P : MvPolynomial (Option (Fin (m + 2))) ℂ, P.IsHomogeneous N →
      let D : ℂ → (Fin (m + 2) → ℂ) → (ℕ → MvPolynomial (Option (Fin (m + 2))) ℂ) → Prop := fun c a W =>
        P = C c * X none ^ N + X none ^ (N - 1) * ∑ j, C (a j) * X (some j) + ∑ l ∈ Finset.Icc 2 N, W l ∧
        ∀ l ∈ Finset.Icc 2 N, (W l).IsHomogeneous N ∧ lap (W l) = -((l * (l + m) : ℂ) • W l)
      (∃ c a W, D c a W) ∧ ∀ c a W, D c a W → ∫ s : Sph m, eval (onSphere s) P ∂(sigma m) = c)

/-- The generator of the dilations, defined before Lemma 3.2. -/
def Generator : Prop := ∀ m N : ℕ, ∃! Θ : PN m N →ₗ[ℂ] PN m N, IsDil Θ

/-- Lemma 3.2. Lebesgue measure on `𝒫_N` is the image of Lebesgue measure on `ℂ^k` under a linear
isomorphism; the statement holds for every such isomorphism. -/
def Lem_3_2 : Prop := ∀ m N : ℕ, 1 ≤ N → FiniteDimensional ℂ (PN m N) ∧
  ∀ Δ Θ : PN m N →ₗ[ℂ] PN m N, IsLap Δ → IsDil Θ → ∀ ε : ℝ, 0 < ε →
    ∀ (k : ℕ) (φ : (Fin k → ℂ) ≃ₗ[ℂ] PN m N), ∀ᵐ w : Fin k → ℂ, Generic (Δ + (ε : ℂ) • Θ) (φ w)

/-- Lemma 3.3. The last part holds for every zero `q'` of `p_*` with `L(q') = 1`. -/
def Lem_3_3 : Prop := ∀ m N : ℕ, 1 ≤ N → ∀ Δ Θ : PN m N →ₗ[ℂ] PN m N, IsLap Δ → IsDil Θ →
  ∀ ε : ℝ, 0 < ε → ∀ p₀ : PN m N,
    let p : ℝ → PN m N := fun t => expo (Δ + (ε : ℂ) • Θ) t p₀
    let ev : PN m N → (Fin (m + 1) → ℂ) → ℂ := fun f => f
    (∀ q, lieNorm q ≤ 1 → ev p₀ q ≠ 0) → Generic (Δ + (ε : ℂ) • Θ) p₀ →
    (∃ t, 0 < t ∧ ∃ q, lieNorm q ≤ 1 ∧ ev (p t) q = 0) →
    ∃ t₀, IsLeast {t | 0 < t ∧ ∃ q, lieNorm q ≤ 1 ∧ ev (p t) q = 0} t₀ ∧
      (∀ q, lieNorm q < 1 → ev (p t₀) q ≠ 0) ∧
      (∃ q', lieNorm q' = 1 ∧ ev (p t₀) q' = 0) ∧
      ∀ q', lieNorm q' = 1 → ev (p t₀) q' = 0 → grad (ev (p t₀)) q' ≠ 0 ∧
        ¬∃ (τ₀ : ℝ) (γ : ℝ → Fin (m + 1) → ℂ), 0 < τ₀ ∧ (∀ τ ∈ Set.Ioo 0 τ₀, lieNorm (γ τ) ≤ 1) ∧
          Tendsto γ (𝓝[>] 0) (𝓝 q') ∧
          (fun τ : ℝ => ev (p t₀) (γ τ) - τ * ev (Δ (p t₀)) (γ τ)) =O[𝓝[>] 0] fun τ => τ ^ 2

/-- Lemma 3.4. -/
def Lem_3_4 : Prop := ∀ m : ℕ,
  (∀ σ : Fin (m + 2) → ℝ, lor σ σ = 1 → ∀ v ∈ flatTube σ, Y₀ v ≠ 0 ∧ (fun j => Y σ v j / Y₀ v) ∈ Dom m) ∧
  (∀ s : Fin (m + 2) → ℂ, dot s s = 1 → (s 0).re = Real.sqrt (∑ i : Fin (m + 1), (s i.succ).im ^ 2) →
    ∃ σ y : Fin (m + 2) → ℝ, s = iota (cx σ + Complex.I • cx y) ∧ lor σ σ = 1 ∧ lor y σ = 0 ∧ 0 ≤ y 0 ∧
      lor y y = 0 ∧ Y₀ (Complex.I • cx y) = 1 ∧ Y σ (Complex.I • cx y) = s) ∧
  ∀ (N : ℕ) (P : MvPolynomial (Option (Fin (m + 2))) ℂ), P.IsHomogeneous N →
    ∀ σ : Fin (m + 2) → ℝ, lor σ σ = 1 → ∀ e, IsBasis σ e →
      ∀ v : Fin (m + 2) → ℂ, lor v (cx σ) = 0 → lor v v = 0 → gfun σ P v = 0 → ddir (gfun σ P) v v = 0 →
        wave e (gfun σ P) v = gfun σ (lap P) v

/-- Lemma 3.5. A polynomial on `T_ℂ` is the restriction of a polynomial `G` on `ℂ^D`. The conclusion
holds for every orthonormal basis of `T` with `e₀ ∈ T₊`, and such a basis exists. -/
def Lem_3_5 : Prop := ∀ (m : ℕ) (σ : Fin (m + 2) → ℝ), lor σ σ = 1 →
  ∀ G : MvPolynomial (Fin (m + 2)) ℂ, (∀ v ∈ flatTube σ, eval v G ≠ 0) →
    ∀ y : Fin (m + 2) → ℝ, lor y σ = 0 → 0 ≤ y 0 → lor y y = 0 →
      let g : (Fin (m + 2) → ℂ) → ℂ := fun v => eval v G
      let v' : Fin (m + 2) → ℂ := Complex.I • cx y
      g v' = 0 → (∃ w, lor w (cx σ) = 0 ∧ ddir g v' w ≠ 0) →
        (∃ e, IsBasis σ e) ∧ ∀ e, IsBasis σ e →
          ddir g v' (cx (e 0)) ≠ 0 ∧ ddir g v' v' = 0 ∧ 0 ≤ (wave e g v' / ddir g v' (cx (e 0))).im

/-- All lemmas of the paper, and the existence of the generator `Θ`. -/
def lemmaStatements : Prop :=
  Lem_2_1 ∧ Lem_2_2 ∧ Lem_2_3 ∧ Lem_2_4 ∧ Lem_2_5 ∧ Generator ∧ Lem_3_2 ∧ Lem_3_3 ∧ Lem_3_4 ∧ Lem_3_5

/-! ### Corollary 1.5(c) with the distance, and the remarks of Section 7 -/

/-- Corollary 1.5(c) in terms of the graph distance: the bound at distance `d(x, y)` for connected
`x, y`, and zero otherwise. -/
def Cor_1_5_c_dist : Prop := ∀ (m : ℕ) (K : ℝ) (C : Set ℂ), IsCompact C → C ⊆ {z | 0 < z.re} →
  ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
    (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → (∀ x, ∑ y ∈ Finset.univ.erase x, J x y ≤ K) →
      ∀ z ∈ C, ∀ (x y : V) (i j : Fin (m + 2)),
        let G := SimpleGraph.fromRel fun x y => 0 < J x y
        (G.Reachable x y →
          ‖ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j‖ ≤ A * Real.exp (-μ * G.dist x y)) ∧
        (¬G.Reachable x y → ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j = 0)

/-- Remark 7.1, `D = 3`: with `u = q₁ + i q₂` and `v = q₁ - i q₂` the Lie ball is a bidisc, `𝒫_N`
consists of the polynomials `∑_{a, b ≤ N} c_{ab} uᵃ vᵇ`, and the mean is the contraction (7.1). -/
def Rem_7_1_three : Prop :=
  let u : (Fin 2 → ℂ) → ℂ := fun q => q 0 + Complex.I * q 1
  let v : (Fin 2 → ℂ) → ℂ := fun q => q 0 - Complex.I * q 1
  let S : ℕ → (ℕ → ℕ → ℂ) → ℂ → ℂ → ℂ := fun N c a b =>
    ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), c k l * a ^ k * b ^ l
  (∀ q : Fin 2 → ℂ, lieNorm (m := 1) q = max ‖u q‖ ‖v q‖) ∧
  (∀ x : Fin 2 → ℝ, v (fun i => x i) = starRingEnd ℂ (u fun i => x i)) ∧
  ∀ N : ℕ,
    (∀ p : (Fin 2 → ℂ) → ℂ, p ∈ PN 1 N ↔ ∃ c, p = fun q => S N c (u q) (v q)) ∧
    (∀ P : MvPolynomial (Option (Fin 3)) ℂ, P.IsHomogeneous N → ∀ c,
      (pfun (m := 1) P = fun q => S N c (u q) (v q)) →
        ∫ s : Sph 1, eval (onSphere s) P ∂(sigma 1) =
          1 / (N + 1) * ∑ k ∈ Finset.range (N + 1), ((N.choose k : ℂ))⁻¹ * c k k) ∧
    ∀ c, (∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → S N c a b ≠ 0) →
      ∑ k ∈ Finset.range (N + 1), ((N.choose k : ℂ))⁻¹ * c k k ≠ 0

/-- Remark 7.1, `D = 2`: the Lie ball is a disc, `𝒫_N` consists of the polynomials in `q` of degree at
most `2N`, and the mean is `4^{-N} (2N choose N)` times the apolar pairing with `(1 + q²)^N`. -/
def Rem_7_1_two : Prop :=
  (∀ q : Fin 1 → ℂ, lieNorm (m := 0) q = ‖q 0‖) ∧
  ∀ N : ℕ,
    (∀ p : (Fin 1 → ℂ) → ℂ, p ∈ PN 0 N ↔
      ∃ c : ℕ → ℂ, p = fun q => ∑ j ∈ Finset.range (2 * N + 1), c j * q 0 ^ j) ∧
    ∀ P : MvPolynomial (Option (Fin 2)) ℂ, P.IsHomogeneous N → ∀ c : ℕ → ℂ,
      (pfun (m := 0) P = fun q => ∑ j ∈ Finset.range (2 * N + 1), c j * q 0 ^ j) →
        ∫ s : Sph 0, eval (onSphere s) P ∂(sigma 0) =
          (2 * N).choose N / 4 ^ N * ∑ j ∈ Finset.range (2 * N + 1), (-1) ^ j * c j *
            ((1 + Polynomial.X ^ 2 : Polynomial ℂ) ^ N).coeff (2 * N - j) / ((2 * N).choose j)

/-- The operator `∑ᵢ ∂_{hᵢ} ∂_{h'ᵢ}` on polynomials in `(h, h')`. -/
noncomputable def crossLap {D : ℕ} (F : MvPolynomial (Fin D ⊕ Fin D) ℂ) : MvPolynomial (Fin D ⊕ Fin D) ℂ :=
  ∑ i, pderiv (Sum.inl i) (pderiv (Sum.inr i) F)

/-- Remark 7.2. With `f(h) = 1 + h·h`, which has no zeros in `Ω`, this is (7.2), its discriminant as a
polynomial in `z²`, and the absence of imaginary zeros for `J > 2/(D-2)`. So there is a zero with
`Re z > 0`, and the operator does not preserve the class of transforms without zeros in `Ω`. -/
def Rem_7_2 : Prop := ∀ m : ℕ,
  let F : MvPolynomial (Fin (m + 2) ⊕ Fin (m + 2)) ℂ :=
    (1 + ∑ i, X (Sum.inl i) ^ 2) * (1 + ∑ i, X (Sum.inr i) ^ 2)
  let W : ℝ → ℂ → ℂ := fun J z => ∑' k : ℕ, ((J ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
    eval (Sum.elim (fun i => if i = 0 then z else 0) fun i => if i = 0 then z else 0) (crossLap^[k] F)
  (∀ h ∈ Omega m, 1 + dot h h ≠ 0) ∧
  (∀ (J : ℝ) (z : ℂ), W J z = z ^ 4 + (2 + 4 * J) * z ^ 2 + 1 + 2 * (m + 2) * J ^ 2) ∧
  (∀ J : ℝ, discrim 1 (2 + 4 * J) (1 + 2 * (m + 2) * J ^ 2) = 8 * J * (2 - m * J)) ∧
  ∀ J : ℝ, 0 < m → 2 / m < J → discrim 1 (2 + 4 * J) (1 + 2 * (m + 2) * J ^ 2) < 0 ∧
    (∀ z : ℂ, W J z = 0 → z.re ≠ 0) ∧ ∃ z : ℂ, 0 < z.re ∧ W J z = 0

/-- Remark 7.3, the exact example: three rotors with `D = 4`. The two zeros are real. -/
def Rem_7_3 : Prop :=
  let I₃ : ℂ → ℂ := fun z => ∫ s : Fin 3 → Sph 2,
    (∏ e : Fin 3, (1 - 1 / 2 * dot (cvec (s (![0, 0, 1] e))) (cvec (s (![1, 2, 2] e)))) ^ 2) *
      ∏ x, (1 + z * cvec (s x) 0) ∂(Measure.pi fun _ => sigma 2)
  (∀ z, I₃ z = 3493 / 3072 - 163 / 1024 * z ^ 2) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ z, I₃ z = 0 ↔ z = r ∨ z = -r

/-- The distance form of Corollary 1.5(c) and the mathematical claims of the remarks. -/
def remarkStatements : Prop := Cor_1_5_c_dist.{u} ∧ Rem_7_1_three ∧ Rem_7_1_two ∧ Rem_7_2 ∧ Rem_7_3

end Challenge
