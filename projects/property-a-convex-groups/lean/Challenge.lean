import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Challenge: definitions and statements

Paper: "Property A for coarsely convex spaces of bounded geometry and exactness of coarsely
convex groups", https://doi.org/10.5281/zenodo.25672527.

This file holds the definitions and the full statements of all numbered results of the paper, in
the order of the paper. It imports only Mathlib. The only proofs are the short ones that a
definition needs in order to typecheck (for example, translations are isometries, and the minimal
tensor norm is a seminorm). Each statement is a `Prop`. `Solution.lean` proves each one.
`Examples.lean` proves that the hypotheses of each statement have examples.
-/

open Set Metric Filter
open scoped RealInnerProductSpace NNReal Topology symmDiff TensorProduct ENNReal

universe u v w

namespace PropA

/-! ### Section 1.1: bounded geometry, Property A, compression -/

/-- `sup_x |B(x,r)| < ∞` for each finite `r`. `encard` is `⊤` on infinite sets, so this
includes finiteness of each ball. -/
def UniformlyLocallyFinite (Z : Type u) [MetricSpace Z] : Prop :=
  ∀ r : ℝ, ∃ M : ℕ, ∀ x : Z, (closedBall x r).encard ≤ M

/-- A `b`-net meets every closed ball of radius `b`. No separation of points is required. -/
def IsNet {X : Type u} [MetricSpace X] (b : ℝ) (Z : Set X) : Prop :=
  ∀ x : X, (closedBall x b ∩ Z).Nonempty

/-- Bounded geometry: there is a uniformly locally finite net. -/
def BoundedGeometry (X : Type u) [MetricSpace X] : Prop :=
  ∃ (b : ℝ) (Z : Set X), IsNet b Z ∧ UniformlyLocallyFinite Z

/-- Yu's Property A, in the probability form of the paper. A probability measure on the
discrete set `Z` is a nonnegative function with sum `1`. -/
def PropertyA (Z : Type u) [MetricSpace Z] : Prop :=
  ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ (S : ℝ) (μ : Z → Z → ℝ),
    (∀ x z, 0 ≤ μ x z) ∧ (∀ x, HasSum (μ x) 1) ∧
    (∀ x, Function.support (μ x) ⊆ closedBall x S) ∧
    ∀ x y, dist x y ≤ R → ∑' z, |μ x z - μ y z| < ε

/-- Yu's Property A, in the pointed finite set form: finite sets `A x ⊆ Z × ℕ` with
`(x,1) ∈ A x`, first coordinates in `B(x,S)`, and `|A x ∆ A y| / |A x ∩ A y| < ε`. -/
def PropertyAFiniteSets (Z : Type u) [MetricSpace Z] : Prop :=
  ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ (S : ℝ) (A : Z → Set (Z × ℕ)),
    (∀ x, (A x).Finite) ∧ (∀ x, (x, 1) ∈ A x) ∧ (∀ x, ∀ p ∈ A x, p.1 ∈ closedBall x S) ∧
    ∀ x y, dist x y ≤ R →
      0 < (A x ∩ A y).ncard ∧ ((A x ∆ A y).ncard : ℝ) / ((A x ∩ A y).ncard : ℝ) < ε

/-- Image distances are at most `A r + B`. -/
def LargeScaleLipschitz {Z : Type u} {H : Type v} [MetricSpace Z] [MetricSpace H]
    (F : Z → H) : Prop :=
  ∃ A B : ℝ, ∀ x y, dist (F x) (F y) ≤ A * dist x y + B

/-- `α` is a compression rate of `Z` if a large-scale Lipschitz map to a Hilbert space
separates pairs at distance `r` by at least `a r^α`, for some `a > 0` and all large `r`. -/
def IsCompressionRate (Z : Type u) [MetricSpace Z] (α : ℝ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (F : Z → H), LargeScaleLipschitz F ∧
      ∃ a > (0 : ℝ), ∃ r₀ : ℝ, ∀ x y, r₀ ≤ dist x y → a * dist x y ^ α ≤ ‖F x - F y‖

/-- The Hilbert compression exponent: the supremum of the compression rates in `[0,1]`. -/
noncomputable def compressionExponent (Z : Type u) [MetricSpace Z] : ℝ :=
  sSup {α : ℝ | α ∈ Icc (0 : ℝ) 1 ∧ IsCompressionRate Z α}

/-- A coarse embedding: image distances lie between two nondecreasing control functions of the
distance, and the lower one tends to infinity. -/
def IsCoarseEmbedding {Z : Type u} {H : Type v} [MetricSpace Z] [MetricSpace H]
    (F : Z → H) : Prop :=
  ∃ ρ₁ ρ₂ : ℝ → ℝ, Monotone ρ₁ ∧ Monotone ρ₂ ∧ Tendsto ρ₁ atTop atTop ∧
    ∀ x y, ρ₁ (dist x y) ≤ dist (F x) (F y) ∧ dist (F x) (F y) ≤ ρ₂ (dist x y)

/-- There is a coarse embedding into a Hilbert space. -/
def CoarselyEmbedsInHilbert (Z : Type u) [MetricSpace Z] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (F : Z → H), IsCoarseEmbedding F

/-! ### Theorem 1.1 -/

/-- The unit vectors of Theorem 1.1. The constants come before `n` and before the points. -/
def HasDescentVectors (Z : Type u) [MetricSpace Z] : Prop :=
  ∃ L K c C₁ : ℝ, 1 ≤ L ∧ 1 ≤ K ∧ 0 < c ∧ 0 < C₁ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∃ ξ : Z → lp (fun _ : Z => ℝ) 2,
      (∀ x z, 0 ≤ ξ x z) ∧ (∀ x, ‖ξ x‖ = 1) ∧
      (∀ x, Function.support (fun z => ξ x z) ⊆ closedBall x (L * n)) ∧
      (∀ x y, ‖ξ x - ξ y‖ ≤ K * dist x y / √n) ∧
      ∀ x y, dist x y ≤ c * n → Real.exp (-C₁ * dist x y ^ 2 / n) ≤ ⟪ξ x, ξ y⟫

/-- A Lipschitz map to a Hilbert space with lower bound `a √r / (1 + log (1 + r))` for all
sufficiently large distances `r`. -/
def HasLogCompressionMap (Z : Type u) [MetricSpace Z] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (F : Z → H), (∃ K : ℝ≥0, LipschitzWith K F) ∧
      ∃ a > (0 : ℝ), ∃ r₀ : ℝ, ∀ x y, r₀ ≤ dist x y →
        a * (√(dist x y) / (1 + Real.log (1 + dist x y))) ≤ ‖F x - F y‖

/-- All conclusions of Theorem 1.1 for the net `Z`. -/
def MainConclusion (Z : Type u) [MetricSpace Z] : Prop :=
  HasDescentVectors Z ∧ PropertyA Z ∧ PropertyAFiniteSets Z ∧ HasLogCompressionMap Z ∧
    1 / 2 ≤ compressionExponent Z

/-- A path `γ : [0,a] → X`. Only the values on `[0,a]` are ever used. No continuity. -/
structure PathIn (X : Type u) where
  /-- the duration `a` -/
  dur : ℝ
  dur_nonneg : 0 ≤ dur
  /-- the map `γ` -/
  toFun : ℝ → X

/-- Coarse convexity, Fukaya and Oguni, Definition 3.1. `𝓛` is the family of paths. There is no
continuity, reversal or concatenation property. -/
def CoarselyConvex (X : Type u) [MetricSpace X] : Prop :=
  ∃ (lam E k C : ℝ) (θ : ℝ≥0 → ℝ≥0) (𝓛 : Set (PathIn X)),
    1 ≤ lam ∧ 1 ≤ E ∧ 0 ≤ k ∧ 0 ≤ C ∧ Monotone θ ∧
    -- every ordered pair of points is joined by a path of the family
    (∀ v w : X, ∃ γ ∈ 𝓛, γ.toFun 0 = v ∧ γ.toFun γ.dur = w) ∧
    -- each path is a `(lam, k)`-quasigeodesic
    (∀ γ ∈ 𝓛, ∀ s ∈ Icc 0 γ.dur, ∀ t ∈ Icc 0 γ.dur,
      lam⁻¹ * |s - t| - k ≤ dist (γ.toFun s) (γ.toFun t) ∧
      dist (γ.toFun s) (γ.toFun t) ≤ lam * |s - t| + k) ∧
    -- the convexity inequality
    (∀ γ ∈ 𝓛, ∀ η ∈ 𝓛, ∀ t ∈ Icc 0 γ.dur, ∀ s ∈ Icc 0 η.dur, ∀ u ∈ Icc (0 : ℝ) 1,
      dist (γ.toFun (u * t)) (η.toFun (u * s)) ≤
        u * E * dist (γ.toFun t) (η.toFun s) +
          (1 - u) * E * dist (γ.toFun 0) (η.toFun 0) + C) ∧
    -- the parameter inequality
    (∀ γ ∈ 𝓛, ∀ η ∈ 𝓛, ∀ t ∈ Icc 0 γ.dur, ∀ s ∈ Icc 0 η.dur,
      |t - s| ≤ θ (nndist (γ.toFun 0) (η.toFun 0) + nndist (γ.toFun t) (η.toFun s)))

/-- Theorem 1.1. -/
def Theorem_1_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [Nonempty X], CoarselyConvex X →
    ∀ (b : ℝ) (Z : Set X), IsNet b Z → UniformlyLocallyFinite Z → MainConclusion Z

/-- A large-scale Lipschitz map to a Hilbert space with lower bound `a √r / (1 + log (1 + r))` for
all sufficiently large distances `r`. -/
def HasLargeScaleLogCompressionMap (X : Type u) [MetricSpace X] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (F : X → H), LargeScaleLipschitz F ∧
      ∃ a > (0 : ℝ), ∃ r₀ : ℝ, ∀ x y, r₀ ≤ dist x y →
        a * (√(dist x y) / (1 + Real.log (1 + dist x y))) ≤ ‖F x - F y‖

/-- The sentence after Theorem 1.1: the large-scale compression conclusion holds on `X`. The map is
large-scale Lipschitz, because the choice of a net point changes distances by at most `2b`. -/
def Theorem_1_1_on_space : Prop :=
  ∀ (X : Type u) [MetricSpace X] [Nonempty X], CoarselyConvex X → BoundedGeometry X →
    HasLargeScaleLogCompressionMap X ∧ CoarselyEmbedsInHilbert X ∧ 1 / 2 ≤ compressionExponent X

/-! ### Theorem 2.1 -/

/-- The radial hypotheses of Theorem 2.1 with constants `E` and `D`. -/
def RadialHypotheses (X : Type u) [MetricSpace X] (E D : ℝ) : Prop :=
  ∃ m : ℝ → X → X → X, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p x y : X,
    dist p (m t p x) ≤ t * dist p x + D ∧
    dist x (m t p x) ≤ (1 - t) * dist p x + D ∧
    dist (m t p x) (m t p y) ≤ t * E * dist x y + D

/-- Theorem 2.1. -/
def Theorem_2_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [Nonempty X] (b : ℝ) (Z : Set X), IsNet b Z →
    UniformlyLocallyFinite Z → ∀ E D : ℝ, 1 ≤ E → 0 ≤ D → RadialHypotheses X E D →
      MainConclusion Z

/-! ### Lemma 3.1 -/

/-- `δ`-hyperconvexity, for arbitrary families of centers and radii. -/
def Hyperconvex (X : Type u) [MetricSpace X] (δ : ℝ) : Prop :=
  ∀ (ι : Type u) (z : ι → X) (r : ι → ℝ), (∀ i, 0 ≤ r i) →
    (∀ i j, dist (z i) (z j) ≤ r i + r j) → ∃ q : X, ∀ i, dist (z i) q ≤ r i + δ

/-- Lemma 3.1. -/
def Lemma_3_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X] [Nonempty X] (δ : ℝ), 0 ≤ δ → Hyperconvex X δ →
    RadialHypotheses X 1 (2 * δ)

/-! ### Corollary 3.2: spaces -/

/-- The conclusions of Corollary 3.2 for a space `X`: a uniformly locally finite net exists, each
such net has Property A and compression exponent at least `1/2`, and `X` has a coarse embedding
into a Hilbert space. -/
def SpaceConclusion (X : Type u) [MetricSpace X] : Prop :=
  BoundedGeometry X ∧
    (∀ (b : ℝ) (Z : Set X), IsNet b Z → UniformlyLocallyFinite Z →
      PropertyA Z ∧ 1 / 2 ≤ compressionExponent Z) ∧
    CoarselyEmbedsInHilbert X

/-- A constant-speed geodesic from `x` to `y`, parametrized by `[0,1]`. -/
def IsGeodesicPath {X : Type u} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

/-- Each two points are joined by a geodesic. -/
def IsGeodesicSpace (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, IsGeodesicPath γ x y

/-- A Busemann convex geodesic space: the distance between two constant-speed geodesics is a
convex function of the parameter. -/
def BusemannConvex (X : Type u) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧ ∀ (γ η : ℝ → X) (x y x' y' : X), IsGeodesicPath γ x y →
    IsGeodesicPath η x' y' → ConvexOn ℝ (Icc 0 1) fun t => dist (γ t) (η t)

/-- A `CAT(0)` space: a geodesic space in which distances between points on two sides of a
geodesic triangle are at most the distances of the comparison points in the Euclidean plane. The
two sides are `p q` and `p r`. The third side is not needed, and each pair of sides has this form
after a change of names. -/
def IsCAT0 (X : Type u) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧ ∀ (p q r : X) (α β : ℝ → X), IsGeodesicPath α p q → IsGeodesicPath β p r →
    ∀ p' q' r' : EuclideanSpace ℝ (Fin 2), dist p' q' = dist p q → dist p' r' = dist p r →
      dist q' r' = dist q r → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (α s) (β t) ≤ dist (AffineMap.lineMap p' q' s) (AffineMap.lineMap p' r' t)

/-- Isbell's injective hull `E(X)`: the minimal functions `f` with `d(x,y) ≤ f x + f y`. The point
`x` of `X` is the function `d(x,·)`, and the metric of `E(X)` is the supremum distance. -/
def injectiveHull (X : Type u) [MetricSpace X] : Set (X → ℝ) :=
  {f | (∀ x y, dist x y ≤ f x + f y) ∧
    ∀ g : X → ℝ, (∀ x y, dist x y ≤ g x + g y) → (∀ x, g x ≤ f x) → g = f}

/-- Coarse injectivity: each point of the injective hull is at a uniformly bounded distance from
`X`. -/
def CoarselyInjective (X : Type u) [MetricSpace X] : Prop :=
  ∃ δ : ℝ, ∀ f ∈ injectiveHull X, ∃ x : X, ∀ z : X, |f z - dist x z| ≤ δ

/-! ### Corollary 3.2: graphs and complexes -/

/-- The path metric of a connected graph on its vertex set. -/
noncomputable abbrev graphMetric {V : Type u} (G : SimpleGraph V) (hG : G.Connected) :
    MetricSpace V where
  dist x y := G.dist x y
  dist_self x := by simp
  dist_comm x y := by rw [SimpleGraph.dist_comm]
  dist_triangle x y z := by exact_mod_cast hG.dist_triangle
  eq_of_dist_eq_zero {x y} h := (hG.dist_eq_zero_iff).1 (by exact_mod_cast h)

/-- The conclusions of Corollary 3.2 for the vertex set of a graph. -/
def GraphConclusion {V : Type u} (G : SimpleGraph V) (hG : G.Connected) : Prop :=
  letI := graphMetric G hG
  UniformlyLocallyFinite V ∧ PropertyA V ∧ CoarselyEmbedsInHilbert V ∧
    1 / 2 ≤ compressionExponent V

/-- The degrees have a common bound. -/
def BoundedDegree {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ D : ℕ, ∀ v, (G.neighborSet v).encard ≤ D

/-- A family of vertex balls, given as a set of pairs (center, radius), meets pairwise. -/
def BallsMeetPairwise {V : Type u} (G : SimpleGraph V) (S : Set (V × ℕ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ v, G.dist a.1 v ≤ a.2 ∧ G.dist b.1 v ≤ b.2

/-- A Helly graph: each family of pairwise intersecting balls has a common vertex. -/
def IsHellyGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ S : Set (V × ℕ), BallsMeetPairwise G S → ∃ v, ∀ a ∈ S, G.dist a.1 v ≤ a.2

/-- The Helly property only for finite families. -/
def IsFinitelyHellyGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ S : Set (V × ℕ), S.Finite → BallsMeetPairwise G S →
    ∃ v, ∀ a ∈ S, G.dist a.1 v ≤ a.2

section Simplicial

open scoped Classical in
/-- The faces of the link of `σ`: the nonempty `τ`, disjoint from `σ`, with `σ ∪ τ` a face. -/
def linkFaces {V : Type u} (K : AbstractSimplicialComplex V) (σ : Finset V) : Set (Finset V) :=
  {τ | τ.Nonempty ∧ Disjoint σ τ ∧ σ ∪ τ ∈ K.faces}

open scoped Classical in
/-- A complex, given by its set of faces, is flag if each nonempty finite set of pairwise adjacent
vertices is a face. (For `a = b` the condition says that `a` is a vertex.) -/
def IsFlag {V : Type u} (F : Set (Finset V)) : Prop :=
  ∀ s : Finset V, s.Nonempty → (∀ a ∈ s, ∀ b ∈ s, {a, b} ∈ F) → s ∈ F

open scoped Classical in
/-- A complex is 6-large if it is flag and each embedded cycle of length `4` or `5` has a
diagonal. -/
def IsSixLarge {V : Type u} (F : Set (Finset V)) : Prop :=
  IsFlag F ∧ ∀ n : ℕ, 4 ≤ n → n < 6 → ∀ c : ZMod n → V, Function.Injective c →
    (∀ i, {c i, c (i + 1)} ∈ F) → ∃ i j, j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ {c i, c j} ∈ F

open scoped Classical in
/-- The 1-skeleton of a simplicial complex. -/
def oneSkeleton {V : Type u} (K : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ {a, b} ∈ K.faces
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open scoped Classical in
/-- Homotopy of edge paths with fixed ends in a simplicial complex: generated by the removal of a
backtrack and by the replacement of two sides of a triangle by the third side. -/
inductive EdgeHomotopic {V : Type u} (K : AbstractSimplicialComplex V) :
    ∀ {a b : V}, (oneSkeleton K).Walk a b → (oneSkeleton K).Walk a b → Prop
  | refl {a b} (p : (oneSkeleton K).Walk a b) : EdgeHomotopic K p p
  | symm {a b} {p q : (oneSkeleton K).Walk a b} : EdgeHomotopic K p q → EdgeHomotopic K q p
  | trans {a b} {p q r : (oneSkeleton K).Walk a b} :
      EdgeHomotopic K p q → EdgeHomotopic K q r → EdgeHomotopic K p r
  | cons {a b c} (h : (oneSkeleton K).Adj a b) {p q : (oneSkeleton K).Walk b c} :
      EdgeHomotopic K p q → EdgeHomotopic K (.cons h p) (.cons h q)
  | backtrack {a b c} (h : (oneSkeleton K).Adj a b) (p : (oneSkeleton K).Walk a c) :
      EdgeHomotopic K (.cons h (.cons h.symm p)) p
  | triangle {a b c d} (h₁ : (oneSkeleton K).Adj a b) (h₂ : (oneSkeleton K).Adj b c)
      (h₃ : (oneSkeleton K).Adj a c) (p : (oneSkeleton K).Walk c d) :
      {a, b, c} ∈ K.faces → EdgeHomotopic K (.cons h₁ (.cons h₂ p)) (.cons h₃ p)

/-- A simplicial complex is simply connected: it is connected and each closed edge path is
homotopic to the constant path. (The edge path group is the fundamental group.) -/
def IsSimplyConnected {V : Type u} (K : AbstractSimplicialComplex V) : Prop :=
  (oneSkeleton K).Connected ∧
    ∀ (v : V) (p : (oneSkeleton K).Walk v v), EdgeHomotopic K p .nil

/-- A systolic complex: connected, simply connected, and the link of each simplex is 6-large. -/
def IsSystolic {V : Type u} (K : AbstractSimplicialComplex V) : Prop :=
  IsSimplyConnected K ∧ ∀ σ ∈ K.faces, IsSixLarge (linkFaces K σ)

end Simplicial

/-! ### Combinatorial 2-complexes and quadric complexes -/

/-- A combinatorial 2-complex with vertex set `V`. The edges are given by oriented edges ("darts")
with a reversal, so loops and multiple edges are allowed. Each face `f` is a polygon with `len f`
sides, attached along the closed edge path `bd f`. -/
structure TwoComplex (V : Type u) where
  Dart : Type u
  src : Dart → V
  tgt : Dart → V
  rev : Dart → Dart
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  src_rev : ∀ d, src (rev d) = tgt d
  Face : Type u
  len : Face → ℕ
  len_pos : ∀ f, 0 < len f
  bd : ∀ f, ZMod (len f) → Dart
  closed : ∀ f i, src (bd f (i + 1)) = tgt (bd f i)

namespace TwoComplex

variable {V : Type u} (X : TwoComplex V)

/-- A reading of a face: the face, the first side and the direction. -/
def Reading : Type u := Σ f : X.Face, ZMod (X.len f) × Bool

/-- The boundary path of a face, read from a given side in a given direction. -/
def path (c : X.Reading) (i : ℕ) : X.Dart :=
  if c.2.2 then X.bd c.1 (c.2.1 + i) else X.rev (X.bd c.1 (c.2.1 - i))

/-- The full boundary path of a reading. -/
def boundary (c : X.Reading) : List X.Dart := (List.range (X.len c.1)).map (X.path c)

/-- The 1-skeleton as a simple graph. It has the same path metric on the vertices. -/
def graph : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ d, X.src d = v ∧ X.tgt d = w
  symm := ⟨fun v w ⟨h, d, h1, h2⟩ => ⟨h.symm, X.rev d, by rw [X.src_rev, h2], by
    rw [← X.src_rev, X.rev_rev, h1]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `l` is an edge path from `v` to `w`. -/
inductive IsPath : V → List X.Dart → V → Prop
  | nil (v) : IsPath v [] v
  | cons {w d l} : IsPath (X.tgt d) l w → IsPath (X.src d) (d :: l) w

/-- Homotopy of edge paths that start at `v`, with fixed ends: generated by the removal of a
backtrack and by the removal of a boundary path of a face. -/
inductive Homotopic : V → List X.Dart → List X.Dart → Prop
  | refl (v l) : Homotopic v l l
  | symm {v l l'} : Homotopic v l l' → Homotopic v l' l
  | trans {v l l' l''} : Homotopic v l l' → Homotopic v l' l'' → Homotopic v l l''
  | cons {d l l'} : Homotopic (X.tgt d) l l' → Homotopic (X.src d) (d :: l) (d :: l')
  | backtrack (d l) : Homotopic (X.src d) (d :: X.rev d :: l) l
  | face (c : X.Reading) (l) : Homotopic (X.src (X.path c 0)) (X.boundary c ++ l) l

/-- Connected, and each closed edge path is homotopic to the constant path. -/
def IsSimplyConnected : Prop :=
  X.graph.Connected ∧ ∀ v l, X.IsPath v l v → X.Homotopic v l []

/-- A locally quadric complex (Hoda, "Quadric complexes", definition of locally quadric): each face is a
square, and the four conditions hold. -/
structure IsLocallyQuadric : Prop where
  /-- each face is a square -/
  square : ∀ f, X.len f = 4
  /-- the attaching maps are immersions -/
  immersed : ∀ f i, X.bd f (i + 1) ≠ X.rev (X.bd f i)
  /-- two squares that agree along a path of length three are the same square, read in the same
  way (the diagram factors through the fold map) -/
  fold : ∀ c c' : X.Reading, X.path c 0 = X.path c' 0 → X.path c 1 = X.path c' 1 →
    X.path c 2 = X.path c' 2 → c = c'
  /-- two squares with a common path of length two and an immersed boundary: the boundary is the
  boundary path of a square -/
  two : ∀ c c' : X.Reading, X.path c 0 = X.path c' 0 → X.path c 1 = X.path c' 1 →
    X.path c 2 ≠ X.path c' 2 → X.path c 3 ≠ X.path c' 3 →
    ∃ s : X.Reading, X.path s 0 = X.path c 2 ∧ X.path s 1 = X.path c 3 ∧
      X.path s 2 = X.rev (X.path c' 3) ∧ X.path s 3 = X.rev (X.path c' 2)
  /-- three squares around a vertex with an immersed boundary hexagon: two squares with a common
  side, which is a long diagonal, have the same boundary. The square `c i` has the sides
  `e i`, `x i`, `y i` and the reverse of `e (i+1)`, where `e i` are the three inner edges. -/
  three : ∀ c : ZMod 3 → X.Reading, (∀ i, X.path (c i) 3 = X.rev (X.path (c (i + 1)) 0)) →
    (∀ i, X.path (c (i + 1)) 1 ≠ X.rev (X.path (c i) 2)) →
    ∃ (j : ZMod 3) (δ : X.Dart) (s s' : X.Reading),
      X.path s 0 = X.path (c j) 2 ∧ X.path s 1 = X.path (c (j + 1)) 1 ∧
      X.path s 2 = X.path (c (j + 1)) 2 ∧ X.path s 3 = X.rev δ ∧
      X.path s' 0 = X.path (c (j + 2)) 1 ∧ X.path s' 1 = X.path (c (j + 2)) 2 ∧
      X.path s' 2 = X.path (c j) 1 ∧ X.path s' 3 = δ

/-- A quadric complex: simply connected and locally quadric. -/
def IsQuadric : Prop := X.IsSimplyConnected ∧ X.IsLocallyQuadric

end TwoComplex

/-! ### The statement of Corollary 3.2 -/

/-- Corollary 3.2. The clauses are, in the order of the paper: Busemann convex geodesic spaces,
`CAT(0)` spaces, coarsely injective spaces, systolic complexes, Helly graphs (also with the Helly
property only for finite families), and 1-skeleta of quadric complexes. -/
def Corollary_3_2 : Prop :=
  (∀ (X : Type u) [MetricSpace X] [Nonempty X], BoundedGeometry X → BusemannConvex X →
    SpaceConclusion X) ∧
  (∀ (X : Type u) [MetricSpace X] [Nonempty X], BoundedGeometry X → IsCAT0 X →
    SpaceConclusion X) ∧
  (∀ (X : Type u) [MetricSpace X] [Nonempty X], BoundedGeometry X → CoarselyInjective X →
    SpaceConclusion X) ∧
  (∀ (V : Type u) (K : AbstractSimplicialComplex V) (h : IsSystolic K),
    @UniformlyLocallyFinite V (graphMetric _ h.1.1) → GraphConclusion (oneSkeleton K) h.1.1) ∧
  (∀ (V : Type u) (G : SimpleGraph V) (h : IsHellyGraph G), BoundedDegree G →
    GraphConclusion G h.1) ∧
  (∀ (V : Type u) (G : SimpleGraph V) (h : IsFinitelyHellyGraph G), BoundedDegree G →
    GraphConclusion G h.1) ∧
  (∀ (V : Type u) (X : TwoComplex V) (h : X.IsQuadric), BoundedDegree X.graph →
    GraphConclusion X.graph h.1.1)

/-! ### Lemma 3.3 -/

/-- Lemma 3.3. -/
def Lemma_3_3 : Prop :=
  ∀ (Y W : Type u) [MetricSpace Y] [MetricSpace W] [Nonempty Y] [Nonempty W],
    UniformlyLocallyFinite Y → UniformlyLocallyFinite W →
    ∀ (f : Y → W) (a b : ℝ), 1 ≤ a → 1 ≤ b →
      (∀ x y, dist (f x) (f y) ≤ a * dist x y) →
      (∀ x y, dist x y ≤ b * (dist (f x) (f y) + 1)) →
      (PropertyA W → PropertyA Y) ∧
      (HasLogCompressionMap W → HasLogCompressionMap Y ∧ 1 / 2 ≤ compressionExponent Y)

/-! ### Exact C*-algebras

`A ⊗_min B` is the completion of the algebraic tensor product for the norm
`‖t‖ = sup ‖(ρ ⊗ σ)(t)‖`, over all representations `ρ` of `A` and `σ` of `B` on Hilbert spaces.
`A` is exact if `A ⊗_min -` keeps short exact sequences of C*-algebras exact. -/

section MinimalTensor

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- `ρ ⊗ σ` on the algebraic tensor product, with values in the bounded operators on `H ⊗ K`.
The operator norm is the same on `H ⊗ K` and on its completion. -/
noncomputable def repTensor {H : Type u} {K : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    A ⊗[ℂ] B →ₗ[ℂ] (H ⊗[ℂ] K →L[ℂ] H ⊗[ℂ] K) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => TensorProduct.mapL (ρ a) (σ b))
    (fun _ _ _ => by rw [map_add, TensorProduct.mapL_add_left])
    (fun _ _ _ => by rw [map_smul, TensorProduct.mapL_smul_left])
    (fun _ _ _ => by rw [map_add, TensorProduct.mapL_add_right])
    (fun _ _ _ => by rw [map_smul, TensorProduct.mapL_smul_right]))

/-- The values `‖(ρ ⊗ σ)(t)‖` over all pairs of representations. -/
def repNorms (t : A ⊗[ℂ] B) : Set ℝ :=
  {r | ∃ (H : Type u) (K : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
    r = ‖repTensor ρ σ t‖}

lemma repNorms_nonempty (t : A ⊗[ℂ] B) : (repNorms t).Nonempty :=
  ⟨_, PUnit, PUnit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 0, 0, rfl⟩

lemma repNorms_bddAbove (t : A ⊗[ℂ] B) : BddAbove (repNorms t) := by
  suffices h : ∃ C, ∀ r ∈ repNorms t, r ≤ C from h
  induction t with
  | tmul a b =>
    refine ⟨‖a‖ * ‖b‖, ?_⟩
    rintro _ ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩
    refine (TensorProduct.norm_mapL_le (ρ a) (σ b)).trans ?_
    gcongr
    · exact NonUnitalStarAlgHom.norm_apply_le ρ a
    · exact NonUnitalStarAlgHom.norm_apply_le σ b
  | add s t hs ht =>
    obtain ⟨C, hC⟩ := hs
    obtain ⟨D, hD⟩ := ht
    refine ⟨C + D, ?_⟩
    rintro _ ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC _ ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩)
      (hD _ ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩))

/-- The minimal (spatial) norm on the algebraic tensor product. -/
noncomputable def minNorm (t : A ⊗[ℂ] B) : ℝ := sSup (repNorms t)

variable (A B) in
/-- The minimal norm as a seminorm on the additive group. -/
noncomputable def minSeminorm : AddGroupSeminorm (A ⊗[ℂ] B) where
  toFun := minNorm
  map_zero' := le_antisymm
    (csSup_le (repNorms_nonempty 0) (by rintro _ ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩; simp))
    (le_csSup_of_le (repNorms_bddAbove 0) (repNorms_nonempty 0).some_mem
      (by obtain ⟨H, K, _, _, _, _, _, _, ρ, σ, h⟩ := (repNorms_nonempty (0 : A ⊗[ℂ] B)).some_mem
          rw [h]; positivity))
  add_le' s t := csSup_le (repNorms_nonempty _) (by
    rintro _ ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (repNorms_bddAbove s) ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩)
      (le_csSup (repNorms_bddAbove t) ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩)))
  neg' t := by
    have : repNorms (-t) = repNorms t := by
      ext r
      constructor <;> rintro ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩ <;>
        exact ⟨H, K, _, _, _, _, _, _, ρ, σ, by rw [map_neg, norm_neg]⟩
    unfold minNorm; rw [this]

variable (A B) in
/-- The algebraic tensor product with the minimal norm. -/
def AlgTensor : Type (max u v) := A ⊗[ℂ] B

noncomputable instance : AddCommGroup (AlgTensor A B) := inferInstanceAs (AddCommGroup (A ⊗[ℂ] B))

noncomputable instance : SeminormedAddCommGroup (AlgTensor A B) :=
  AddGroupSeminorm.toSeminormedAddCommGroup (minSeminorm A B)

variable (A B) in
/-- The minimal tensor product `A ⊗_min B`. -/
abbrev MinTensor : Type (max u v) := UniformSpace.Completion (AlgTensor A B)

variable (A) in
/-- `id ⊗ φ : A ⊗_min B → A ⊗_min C` for a `*`-homomorphism `φ : B → C`: the continuous extension
of the algebraic map. -/
noncomputable def MinTensor.map {C : Type w} [NonUnitalCStarAlgebra C] (φ : B →⋆ₙₐ[ℂ] C) :
    MinTensor A B → MinTensor A C :=
  UniformSpace.Completion.map (α := AlgTensor A B) (β := AlgTensor A C)
    (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (φ : B →ₗ[ℂ] C))

end MinimalTensor

/-- `A` is an exact C*-algebra: for each short exact sequence `0 → J → B → Q → 0` of C*-algebras,
the sequence `0 → A ⊗_min J → A ⊗_min B → A ⊗_min Q → 0` is exact. -/
def IsExactCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (J B Q : Type v) [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra Q]
    (ι : J →⋆ₙₐ[ℂ] B) (π : B →⋆ₙₐ[ℂ] Q),
    Function.Injective ι → (∀ b, π b = 0 ↔ b ∈ range ι) → Function.Surjective π →
      Function.Injective (MinTensor.map A ι) ∧
      (∀ x, MinTensor.map A π x = 0 ↔ x ∈ range (MinTensor.map A ι)) ∧
      Function.Surjective (MinTensor.map A π)

/-! ### Exact groups -/

section ReducedGroupAlgebra

variable (G : Type u) [Group G]

/-- Left translation on `ℓ²(G)`: `(λ_g f)(h) = f(g⁻¹ h)`. -/
noncomputable def leftTranslation (g : G) :
    lp (fun _ : G => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : G => ℂ) 2 where
  toFun f := ⟨fun h => f (g⁻¹ * h), by
    have h := (lp.memℓp f).summable (by norm_num)
    exact memℓp_gen ((Equiv.mulLeft g⁻¹).summable_iff.2 h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq fun h => ‖f h‖ ^ (2 : ℝ≥0∞).toReal

/-- The reduced group C*-algebra: the norm closure in `B(ℓ²(G))` of the `*`-algebra generated by
the left translations. -/
noncomputable def reducedCStarAlgebra :
    StarSubalgebra ℂ (lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2) :=
  (StarAlgebra.adjoin ℂ
    (range fun g => (leftTranslation G g).toContinuousLinearMap)).topologicalClosure

noncomputable instance : CStarAlgebra (reducedCStarAlgebra G) :=
  StarSubalgebra.cstarAlgebra _ (h_closed := StarSubalgebra.isClosed_topologicalClosure _)

/-- A discrete group is exact if its reduced C*-algebra is exact. -/
def ExactGroup : Prop := IsExactCStarAlgebra.{u, v} (reducedCStarAlgebra G)

end ReducedGroupAlgebra

/-! ### Property A of a group, and proper actions -/

/-- A proper left-invariant metric on a discrete group. -/
def IsProperLeftInvariant (G : Type u) [Group G] (m : MetricSpace G) : Prop :=
  (∀ g x y : G, dist (g * x) (g * y) = dist x y) ∧ ∀ (x : G) (r : ℝ), (closedBall x r).Finite

/-- Property A of a countable discrete group: a proper left-invariant metric exists, and each
such metric has Property A. -/
def GroupPropertyA (G : Type u) [Group G] : Prop :=
  (∃ m : MetricSpace G, IsProperLeftInvariant G m) ∧
    ∀ m : MetricSpace G, IsProperLeftInvariant G m → @PropertyA G m

/-- A metrically proper action: each bounded displacement set is finite. -/
def MetricallyProper (G : Type u) (X : Type v) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  ∀ (x : X) (r : ℝ), {g : G | dist x (g • x) ≤ r}.Finite

/-! ### Corollary 3.4 -/

/-- The conclusion of Corollary 3.4 for a space `X`: each countable discrete group that acts
metrically properly by isometries on `X` has Property A and is exact. -/
def ProperActionConclusion (X : Type v) [MetricSpace X] : Prop :=
  ∀ (G : Type u) [Group G] [Countable G] [MulAction G X] [IsIsometricSMul G X],
    MetricallyProper G X → GroupPropertyA G ∧ ExactGroup.{u, w} G

/-- Corollary 3.4: coarsely convex spaces, and then the spaces of Corollary 3.2 in the same
order. For a graph or a complex the space is its vertex set with the path metric. -/
def Corollary_3_4 : Prop :=
  (∀ (X : Type v) [MetricSpace X] [Nonempty X], BoundedGeometry X → CoarselyConvex X →
    ProperActionConclusion.{u, v, w} X) ∧
  (∀ (X : Type v) [MetricSpace X] [Nonempty X], BoundedGeometry X → BusemannConvex X →
    ProperActionConclusion.{u, v, w} X) ∧
  (∀ (X : Type v) [MetricSpace X] [Nonempty X], BoundedGeometry X → IsCAT0 X →
    ProperActionConclusion.{u, v, w} X) ∧
  (∀ (X : Type v) [MetricSpace X] [Nonempty X], BoundedGeometry X → CoarselyInjective X →
    ProperActionConclusion.{u, v, w} X) ∧
  (∀ (V : Type v) (K : AbstractSimplicialComplex V) (h : IsSystolic K),
    @UniformlyLocallyFinite V (graphMetric _ h.1.1) →
      @ProperActionConclusion.{u, v, w} V (graphMetric _ h.1.1)) ∧
  (∀ (V : Type v) (Γ : SimpleGraph V) (h : IsHellyGraph Γ), BoundedDegree Γ →
    @ProperActionConclusion.{u, v, w} V (graphMetric Γ h.1)) ∧
  (∀ (V : Type v) (Γ : SimpleGraph V) (h : IsFinitelyHellyGraph Γ), BoundedDegree Γ →
    @ProperActionConclusion.{u, v, w} V (graphMetric Γ h.1)) ∧
  (∀ (V : Type v) (X : TwoComplex V) (h : X.IsQuadric), BoundedDegree X.graph →
    @ProperActionConclusion.{u, v, w} V (graphMetric X.graph h.1.1))

/-! ### Corollary 3.5: geometric actions -/

section Geometric

variable (G : Type u) [Group G]

/-- A geometric action on a metric space: by isometries, proper (each compact set meets only
finitely many of its translates) and cocompact. -/
def IsGeometricAction (X : Type v) [MetricSpace X] [MulAction G X] : Prop :=
  IsIsometricSMul G X ∧ (∀ K : Set X, IsCompact K → {g : G | ((g • ·) '' K ∩ K).Nonempty}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ⋃ g : G, (g • ·) '' K = univ

/-- A coarsely convex group: it acts geometrically on a nonempty proper coarsely convex space. -/
def IsCoarselyConvexGroup : Prop :=
  ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X) (_ : Nonempty X) (_ : MulAction G X),
    CoarselyConvex X ∧ IsGeometricAction G X

/-- A proper action on the vertices of a graph or complex: only finitely many elements take a
given vertex to a given vertex. (This is: each finite set of cells meets only finitely many of its
translates.) -/
def IsProperOnVertices (V : Type v) [MulAction G V] : Prop :=
  ∀ v w : V, {g : G | g • v = w}.Finite

open scoped Classical in
/-- A systolic group: it acts properly and cocompactly by simplicial automorphisms on a systolic
complex. Cocompact means finitely many orbits of simplices. -/
def IsSystolicGroup : Prop :=
  ∃ (V : Type v) (K : AbstractSimplicialComplex V) (_ : MulAction G V), IsSystolic K ∧
    (∀ (g : G), ∀ s ∈ K.faces, s.image (g • ·) ∈ K.faces) ∧ IsProperOnVertices G V ∧
    ∃ F : Set (Finset V), F.Finite ∧ F ⊆ K.faces ∧
      ∀ s ∈ K.faces, ∃ t ∈ F, ∃ g : G, s = t.image (g • ·)

/-- A Helly group: it acts properly and cocompactly by automorphisms on a Helly graph. Cocompact
means finitely many orbits of vertices and edges. -/
def IsHellyGroup : Prop :=
  ∃ (V : Type v) (Γ : SimpleGraph V) (_ : MulAction G V), IsHellyGraph Γ ∧
    (∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w)) ∧ IsProperOnVertices G V ∧
    (∃ F : Set V, F.Finite ∧ ∀ v, ∃ w ∈ F, ∃ g : G, v = g • w) ∧
    ∃ F : Set (V × V), F.Finite ∧ ∀ v w, Γ.Adj v w → ∃ e ∈ F, ∃ g : G, (v, w) = (g • e.1, g • e.2)

/-- An action on a 2-complex by automorphisms: compatible actions on vertices, darts and faces. -/
structure ComplexAction {V : Type v} (X : TwoComplex V) [MulAction G V] where
  dart : MulAction G X.Dart
  face : MulAction G X.Face
  src_smul : ∀ (g : G) d, X.src (g • d) = g • X.src d
  rev_smul : ∀ (g : G) d, X.rev (g • d) = g • X.rev d
  len_smul : ∀ (g : G) f, X.len (g • f) = X.len f
  /-- the boundary of `f` is taken to the boundary of `g • f`, read in some way -/
  bd_smul : ∀ (g : G) f, ∃ c : X.Reading, c.1 = g • f ∧
    ∀ i : ℕ, X.path c i = g • X.bd f i

/-- A quadric group: it acts properly and cocompactly by automorphisms on a quadric complex.
Cocompact means finitely many orbits of vertices, edges and faces. -/
def IsQuadricGroup : Prop :=
  ∃ (V : Type v) (X : TwoComplex V) (_ : MulAction G V) (a : ComplexAction G X), X.IsQuadric ∧
    IsProperOnVertices G V ∧
    (∃ F : Set V, F.Finite ∧ ∀ v, ∃ w ∈ F, ∃ g : G, v = g • w) ∧
    (letI := a.dart; ∃ F : Set X.Dart, F.Finite ∧ ∀ d, ∃ e ∈ F, ∃ g : G, d = g • e) ∧
    (letI := a.face; ∃ F : Set X.Face, F.Finite ∧ ∀ f, ∃ e ∈ F, ∃ g : G, f = g • e)

end Geometric

/-! ### Corollary 3.5: weak Garside groups -/

section Garside

open CategoryTheory

/-- Each two elements have a greatest lower bound and a least upper bound for the relation `r`. -/
def HasLattice {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ a b, (∃ m, r m a ∧ r m b ∧ ∀ c, r c a → r c b → r c m) ∧
    ∃ j, r a j ∧ r b j ∧ ∀ c, r a c → r b c → r j c

/-- A homogeneous categorical Garside structure on a small category `C` (Bessis; Huang and Osajda,
"Helly meets Garside and Artin", Section 4). A unit is an identity morphism. -/
structure GarsideStructure (C : Type u) [Category.{u} C] where
  /-- the automorphism `φ` and its inverse -/
  φ : C ⥤ C
  ψ : C ⥤ C
  φ_ψ : φ ⋙ ψ = 𝟭 C
  ψ_φ : ψ ⋙ φ = 𝟭 C
  /-- the natural transformation from the identity to `φ` -/
  Δ : 𝟭 C ⟶ φ
  /-- the length function -/
  len : ∀ {x y : C}, (x ⟶ y) → ℕ
  len_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), len (f ≫ g) = len f + len g
  len_eq_zero : ∀ {x y : C} (f : x ⟶ y), len f = 0 ↔ ∃ h : x = y, f = eqToHom h
  /-- cancellative -/
  cancel : ∀ {w x y z : C} (a : w ⟶ x) (f g : x ⟶ y) (b : y ⟶ z),
    a ≫ f ≫ b = a ≫ g ≫ b → f = g
  /-- each atom is simple: it divides `Δ`. An atom is a morphism that is not a unit and is not a
  product of two morphisms that are not units. -/
  atom_simple : ∀ {x y : C} (f : x ⟶ y), len f ≠ 0 →
    (∀ (z : C) (g : x ⟶ z) (h : z ⟶ y), f = g ≫ h → len g = 0 ∨ len h = 0) →
      ∃ f' : y ⟶ φ.obj x, f ≫ f' = Δ.app x
  /-- the morphisms from `x`, ordered by left divisibility, are a lattice -/
  lattice_from : ∀ x : C, HasLattice fun f g : Σ y, (x ⟶ y) => ∃ h : f.1 ⟶ g.1, f.2 ≫ h = g.2
  /-- the morphisms to `x`, ordered by right divisibility, are a lattice -/
  lattice_to : ∀ x : C, HasLattice fun f g : Σ y, (y ⟶ x) => ∃ h : g.1 ⟶ f.1, h ≫ f.2 = g.2

/-- Finite type: the set of simple morphisms is finite. -/
def GarsideStructure.FiniteType {C : Type u} [Category.{u} C] (S : GarsideStructure C) : Prop :=
  Finite {f : Σ x y : C, (x ⟶ y) // ∃ f' : f.2.1 ⟶ S.φ.obj f.1, f.2.2 ≫ f' = S.Δ.app f.1}

/-- A weak Garside group of finite type: a group isomorphic to the isotropy group of an object in
the enveloping groupoid of a category with a homogeneous Garside structure of finite type. -/
def IsWeakGarsideGroupOfFiniteType (G : Type u) [Group G] : Prop :=
  ∃ (C : Type v) (_ : Category.{v} C) (S : GarsideStructure C), S.FiniteType ∧
    ∃ x : C, Nonempty (G ≃* (FreeGroupoid.mk x ⟶ FreeGroupoid.mk x))

end Garside

/-! ### Corollary 3.5: Artin groups of type FC -/

section Artin

/-- The alternating word `a b a ...` of length `m`. -/
def altWord {α : Type u} (a b : α) : ℕ → List α
  | 0 => []
  | m + 1 => a :: altWord b a m

variable {B : Type u} (M : CoxeterMatrix B)

/-- The relators `(s t s ...) (t s t ...)⁻¹`, with `M s t` letters in each word, for `s ≠ t` with
`M s t ≠ ∞`. As in Mathlib, the value `0` of a Coxeter matrix stands for `∞`. -/
def artinRelators : Set (FreeGroup B) :=
  {r | ∃ s t, s ≠ t ∧ M s t ≠ 0 ∧ r = ((altWord s t (M s t)).map FreeGroup.of).prod *
    ((altWord t s (M s t)).map FreeGroup.of).prod⁻¹}

/-- The Artin group of a Coxeter matrix. -/
abbrev ArtinGroup : Type u := PresentedGroup (artinRelators M)

/-- The Coxeter matrix of a subset of the generators. -/
def restrictMatrix (T : Set B) : CoxeterMatrix T where
  M := fun s t => M s t
  isSymm := by ext s t; exact M.symmetric t s
  diagonal s := M.diagonal s
  off_diagonal s t h := M.off_diagonal s t fun e => h (Subtype.ext e)

/-- Type FC: each set of generators without the label `∞` generates a finite Coxeter group. -/
def IsTypeFC : Prop :=
  ∀ T : Set B, (∀ s ∈ T, ∀ t ∈ T, M s t ≠ 0) → Finite (restrictMatrix M T).Group

end Artin

/-- Corollary 3.5. The clauses are, in the order of the paper: coarsely convex groups, systolic
groups, Helly groups, quadric groups, weak Garside groups of finite type, and Artin groups of type
FC (with finitely many generators). -/
def Corollary_3_5 : Prop :=
  (∀ (G : Type u) [Group G], IsCoarselyConvexGroup.{u, v} G → ExactGroup.{u, w} G) ∧
  (∀ (G : Type u) [Group G], IsSystolicGroup.{u, v} G → ExactGroup.{u, w} G) ∧
  (∀ (G : Type u) [Group G], IsHellyGroup.{u, v} G → ExactGroup.{u, w} G) ∧
  (∀ (G : Type u) [Group G], IsQuadricGroup.{u, v} G → ExactGroup.{u, w} G) ∧
  (∀ (G : Type u) [Group G], IsWeakGarsideGroupOfFiniteType.{u, v} G → ExactGroup.{u, w} G) ∧
  (∀ (B : Type u) [Finite B] (M : CoxeterMatrix B), IsTypeFC M → ExactGroup.{u, w} (ArtinGroup M))

/-! ### Section 4: small cancellation

Graphs are simple graphs with the path metric. Edge paths are lists of oriented edges. -/

/-- The conclusion of Section 4: the vertex set of the graph, with the path metric, has Property A
and Hilbert compression exponent at least `1/2`. -/
def CancellationConclusion {V : Type u} (G : SimpleGraph V) (hG : G.Connected) : Prop :=
  letI := graphMetric G hG
  PropertyA V ∧ 1 / 2 ≤ compressionExponent V

/-! ### Pieces, reduced diagrams and the conditions `C(p)` and `T(4)` -/

namespace TwoComplex

variable {V : Type u} (X : TwoComplex V)

/-- An immersed edge path: consecutive edges are composable and there is no backtrack. -/
def IsImmersedPath (l : List X.Dart) : Prop :=
  l.IsChain fun d e => X.tgt d = X.src e ∧ e ≠ X.rev d

/-- The path `l` lifts to a polygon, starting at the given side in the given direction. -/
def Lifts (c : X.Reading) (l : List X.Dart) : Prop := ∀ j (h : j < l.length), l[j] = X.path c j

/-- The isomorphism of polygons that sends the first reading to the second one is an isomorphism
over the complex. -/
def SameReading (c c' : X.Reading) : Prop :=
  X.len c.1 = X.len c'.1 ∧ ∀ j, X.path c j = X.path c' j

/-- The condition `C(p)` for a given notion of piece: no polygon boundary is a concatenation of
fewer than `p` pieces. -/
def SatisfiesC (piece : List X.Dart → Prop) (p : ℕ) : Prop :=
  ∀ c : X.Reading, ¬ ∃ L : List (List X.Dart),
    L.length < p ∧ (∀ l ∈ L, piece l) ∧ L.flatten = X.boundary c

/-- `d` and `e` start at the same vertex, and a polygon has the corner with the sides `d`, `e`. -/
def IsCorner (d e : X.Dart) : Prop := ∃ c : X.Reading, X.path c 0 = X.rev d ∧ X.path c 1 = e

end TwoComplex

/-- A disk diagram (without its map to a target): a finite connected 2-complex in the sphere, such
that the complement is one open disk. It is given by the permutation `next` that sends a side of a
polygon to the next side, where the outer region counts as a polygon. The diagram with one vertex
and no edge is not included. It has no interior vertex. -/
structure DiskDiagram where
  Vert : Type
  cx : TwoComplex.{0} Vert
  finV : Finite Vert
  finD : Finite cx.Dart
  finF : Finite cx.Face
  next : Equiv.Perm cx.Dart
  src_next : ∀ d, cx.src (next d) = cx.tgt d
  bd_next : ∀ f k, cx.bd f (k + 1) = next (cx.bd f k)
  /-- each oriented edge is at most once a side of a face -/
  bd_injective : Function.Injective fun s : Σ f, ZMod (cx.len f) => cx.bd s.1 s.2
  outer : cx.Dart
  /-- the other oriented edges are the sides of one outer polygon -/
  outer_iff : ∀ d, (∀ f k, cx.bd f k ≠ d) ↔ next.SameCycle outer d
  /-- the oriented edges at a vertex are in one cyclic order -/
  rotation : ∀ d e, cx.src d = cx.src e → ∃ n : ℕ, (fun x => next (cx.rev x))^[n] d = e
  connected : cx.graph.Connected
  /-- the Euler characteristic of the disk is one -/
  euler : 2 * Nat.card Vert + 2 * Nat.card cx.Face = Nat.card cx.Dart + 2

/-- An interior vertex: a vertex that is not on the outer polygon. -/
def DiskDiagram.IsInterior (Δ : DiskDiagram) (v : Δ.Vert) : Prop :=
  ∀ d, Δ.cx.src d = v → ¬ Δ.next.SameCycle Δ.outer d

/-- A combinatorial map from a 2-complex to a 2-complex. It sends each polygon isomorphically to a
polygon. -/
structure ComplexMap {W : Type} {V : Type u} (Y : TwoComplex.{0} W) (X : TwoComplex V) where
  onV : W → V
  onD : Y.Dart → X.Dart
  onF : Y.Face → X.Face
  src : ∀ d, X.src (onD d) = onV (Y.src d)
  rev : ∀ d, onD (Y.rev d) = X.rev (onD d)
  len : ∀ f, X.len (onF f) = Y.len f
  bd : ∀ f, ∃ c : X.Reading, c.1 = onF f ∧ ∀ j : ℕ, X.path c j = onD (Y.bd f j)

/-- A disk diagram over `X` is reduced: each nontrivial immersed path of the diagram with two
polygon lifts, which are not identified by an isomorphism over the diagram, maps to a piece. -/
def ComplexMap.IsReduced {V : Type u} {X : TwoComplex V} (piece : List X.Dart → Prop)
    {Δ : DiskDiagram} (Φ : ComplexMap Δ.cx X) : Prop :=
  ∀ l : List Δ.cx.Dart, l ≠ [] → Δ.cx.IsImmersedPath l →
    (∃ c c', Δ.cx.Lifts c l ∧ Δ.cx.Lifts c' l ∧ ¬ Δ.cx.SameReading c c') → piece (l.map Φ.onD)

/-- The condition `T(4)` for a given notion of piece: a reduced disk diagram has no interior vertex
of degree three. -/
def TwoComplex.SatisfiesT4 {V : Type u} (X : TwoComplex V) (piece : List X.Dart → Prop) : Prop :=
  ∀ (Δ : DiskDiagram) (Φ : ComplexMap Δ.cx X), Φ.IsReduced piece →
    ∀ v, Δ.IsInterior v → Nat.card {d // Δ.cx.src d = v} ≠ 3

/-! ### Graphical small cancellation -/

/-- A family of connected graphs over the graph `Θ`. The associated cone construction is
simplicial, so the maps are injective on vertices. In particular they are immersions. -/
structure RelatorFamily {V : Type u} (Θ : SimpleGraph V) where
  ι : Type u
  R : ι → Type u
  graph : ∀ i, SimpleGraph (R i)
  map : ∀ i, graph i →g Θ
  connected : ∀ i, (graph i).Connected
  injective : ∀ i, Function.Injective (map i)

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} (F : RelatorFamily Θ)

/-- The lifts of an edge path of `Θ` to the relator family. -/
def Lift (p : List Θ.Dart) : Type u :=
  {a : Σ i, List (F.graph i).Dart //
    a.2.IsChain (fun d e => d.snd = e.fst) ∧ a.2.map (F.map a.1).mapDart = p}

/-- A piece is a nontrivial immersed path in `Θ` with two distinct lifts to the relator family. -/
def IsPiece (p : List Θ.Dart) : Prop :=
  p ≠ [] ∧ p.IsChain (fun d e => d.snd = e.fst ∧ e ≠ d.symm) ∧ ∃ a b : F.Lift p, a ≠ b

/-- An immersed relator cycle: an immersion of a circle with `n` vertices into a relator. -/
structure Cycle where
  i : F.ι
  n : ℕ
  pos : 0 < n
  x : ZMod n → F.R i
  adj : ∀ k, (F.graph i).Adj (x k) (x (k + 1))
  immersed : ∀ k, x (k + 2) ≠ x k

/-- The graphical disk complex: a disk is attached to `Θ` along each immersed relator cycle. -/
def diskComplex : TwoComplex V where
  Dart := Θ.Dart
  src d := d.fst
  tgt d := d.snd
  rev d := d.symm
  rev_rev d := d.symm_symm
  rev_ne d := d.symm_ne
  src_rev _ := rfl
  Face := F.Cycle
  len c := c.n
  len_pos c := c.pos
  bd c k := (F.map c.i).mapDart ⟨(c.x k, c.x (k + 1)), c.adj k⟩
  closed _ _ := rfl

open scoped Classical in
/-- The cone model: a cone is attached to `Θ` on each relator. The cone tip of the relator `i` is
the vertex `inr i`. -/
def coneModel : AbstractSimplicialComplex (V ⊕ F.ι) where
  faces := {s | s.Nonempty ∧ ((∃ v w, (v = w ∨ Θ.Adj v w) ∧ s ⊆ {.inl v, .inl w}) ∨
    ∃ i x y, (x = y ∨ (F.graph i).Adj x y) ∧ s ⊆ {.inr i, .inl (F.map i x), .inl (F.map i y)})}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    rcases hs.2 with ⟨v, w, h, h'⟩ | ⟨i, x, y, h, h'⟩
    · exact Or.inl ⟨v, w, h, hts.trans h'⟩
    · exact Or.inr ⟨i, x, y, h, hts.trans h'⟩
  singleton_mem := by
    rintro (v | i)
    · exact ⟨by simp, Or.inl ⟨v, v, Or.inl rfl, by simp⟩⟩
    · obtain ⟨x⟩ := (F.connected i).nonempty
      exact ⟨by simp, Or.inr ⟨i, x, x, Or.inl rfl, by simp⟩⟩

/-- The relators are circles. -/
structure Circles where
  len : F.ι → ℕ
  three_le : ∀ i, 3 ≤ len i
  e : ∀ i, ZMod (len i) ≃ F.R i
  adj : ∀ i k l, (F.graph i).Adj (e i k) (e i l) ↔ l = k + 1 ∨ k = l + 1

variable {F} in
/-- The single-polygon model of a family of circles: one polygon is attached along each circle. -/
def Circles.polygonModel (C : F.Circles) : TwoComplex V where
  Dart := Θ.Dart
  src d := d.fst
  tgt d := d.snd
  rev d := d.symm
  rev_rev d := d.symm_symm
  rev_ne d := d.symm_ne
  src_rev _ := rfl
  Face := F.ι
  len := C.len
  len_pos i := by have := C.three_le i; omega
  bd i k := (F.map i).mapDart ⟨(C.e i k, C.e i (k + 1)), (C.adj i _ _).2 (Or.inl rfl)⟩
  closed _ _ := rfl

end RelatorFamily

/-- The configuration that Lemma 4.2 excludes: three edges at a vertex in cyclic order, each a
piece, such that each consecutive pair is a corner of a polygon. -/
def TwoComplex.HasFan {V : Type u} (X : TwoComplex V) (piece : List X.Dart → Prop) : Prop :=
  ∃ g : ZMod 3 → X.Dart, (∀ i j, X.src (g i) = X.src (g j)) ∧ (∀ i, piece [g i]) ∧
    ∀ i, X.IsCorner (g i) (g (i + 1))

/-- Lemma 4.2, for the graphical disk complex and for the single-polygon model. -/
def Lemma_4_2 : Prop :=
  ∀ (V : Type u) (Θ : SimpleGraph V) (F : RelatorFamily Θ),
    (F.diskComplex.SatisfiesT4 F.IsPiece → ¬ F.diskComplex.HasFan F.IsPiece) ∧
    ∀ C : F.Circles, C.polygonModel.SatisfiesT4 F.IsPiece → ¬ C.polygonModel.HasFan F.IsPiece

/-- Theorem 4.1. The three clauses are the graphical `C(6)` case, the graphical `C(4)`-`T(4)` case,
and the `C(4)`-`T(4)` case for the single-polygon model of a family of circles. In the last case it
is enough that the single-polygon model is simply connected. -/
def Theorem_4_1 : Prop :=
  ∀ (V : Type u) (Θ : SimpleGraph V) (hΘ : Θ.Connected) (F : RelatorFamily Θ),
    BoundedDegree (oneSkeleton F.coneModel) →
    (IsSimplyConnected F.coneModel → F.diskComplex.SatisfiesC F.IsPiece 6 →
      CancellationConclusion Θ hΘ) ∧
    (IsSimplyConnected F.coneModel → F.diskComplex.SatisfiesC F.IsPiece 4 →
      F.diskComplex.SatisfiesT4 F.IsPiece → CancellationConclusion Θ hΘ) ∧
    ∀ C : F.Circles, (IsSimplyConnected F.coneModel ∨ C.polygonModel.IsSimplyConnected) →
      C.polygonModel.SatisfiesC F.IsPiece 4 → C.polygonModel.SatisfiesT4 F.IsPiece →
      CancellationConclusion Θ hΘ

/-! ### Proposition 4.3: Hoda's classical small cancellation conditions

The definitions follow N. Hoda, "Quadric complexes", Section 3.1. -/

namespace TwoComplex

variable {V : Type u} (X : TwoComplex V)

/-- The 2-cells are immersed: the boundary paths have no backtrack, also not across the base
point. -/
def Immersed : Prop := ∀ f k, X.bd f (k + 1) ≠ X.rev (X.bd f k)

/-- The reading of the same face in the other direction. It starts with the same side, reversed. -/
def Reading.flip {X : TwoComplex V} (c : X.Reading) : X.Reading := ⟨c.1, c.2.1, !c.2.2⟩

/-- A daisy with `p` petals in `X`. In Hoda's text this is a disk diagram over `X` with a central
2-cell, whose boundary path is covered by `p` nontrivial arcs. Each arc is the intersection with
one more 2-cell, a petal, whose remaining boundary path is a boundary arc of the diagram. Such a
diagram and its map to `X` are determined by the following data: the central face, the nodes on its
boundary path, and the petals. The arc `i` goes from the step `node i` to the step `node (i + 1)`.
The petal `i` is read from the start of its arc. For `p = 1` the arc is the closed boundary
path. -/
structure Daisy (p : ℕ) where
  centre : X.Reading
  node : ℕ → ℕ
  node_zero : node 0 = 0
  node_last : node p = X.len centre.1
  node_lt : ∀ i < p, node i < node (i + 1)
  petal : ℕ → X.Reading
  arc : ∀ i < p, ∀ j, node i + j < node (i + 1) →
    X.path centre (node i + j) = X.path (petal i) j
  rest : ∀ i < p, node (i + 1) - node i < X.len (petal i).1

/-- The arc `i` is foldable: the boundary paths of the central 2-cell and of the petal, based and
oriented so that they coincide on the arc, are the same closed path of `X`. -/
def Daisy.Foldable {X : TwoComplex V} {p : ℕ} (D : X.Daisy p) (i : ℕ) : Prop :=
  X.len D.centre.1 = X.len (D.petal i).1 ∧
    ∀ j, X.path D.centre (D.node i + j) = X.path (D.petal i) j

/-- A jasmine with `q` petals in `X`. In Hoda's text this is a disk diagram over `X` with one
internal vertex, such that the internal arcs are edges at this vertex, and such that the boundary is
the concatenation of the boundary arcs of the 2-cells, the petals. Such a diagram and its map to `X`
are determined by the internal edges `spoke i`, which start at the internal vertex, and by the
petals. The petal `i` arrives along `spoke i`, leaves along `spoke (i + 1)`, and has a nontrivial
remaining boundary path. -/
structure Jasmine (q : ℕ) where
  spoke : ZMod q → X.Dart
  petal : ZMod q → X.Reading
  enter : ∀ i, X.path (petal i) 0 = X.rev (spoke i)
  leave : ∀ i, X.path (petal i) 1 = spoke (i + 1)
  rest : ∀ i, 2 < X.len (petal i).1

/-- The internal arc `spoke (i + 1)` is foldable: the boundary paths of its two petals, read from
this edge, are the same closed path of `X`. -/
def Jasmine.Foldable {X : TwoComplex V} {q : ℕ} (J : X.Jasmine q) (i : ZMod q) : Prop :=
  X.len (J.petal i).1 = X.len (J.petal (i + 1)).1 ∧
    ∀ j, X.path (J.petal i) (1 + j) = X.path (J.petal (i + 1)).flip j

/-- Hoda's condition `C(p)`: the 2-cells are immersed, and each daisy with fewer than `p` petals is
foldable along an arc of its central 2-cell. -/
def HodaC (p : ℕ) : Prop := X.Immersed ∧ ∀ q < p, ∀ D : X.Daisy q, ∃ i < q, D.Foldable i

/-- Hoda's condition `T(q)`: the 2-cells are immersed, and each jasmine with fewer than `q` petals
is foldable along an internal arc. A jasmine has at least three petals. -/
def HodaT (q : ℕ) : Prop :=
  X.Immersed ∧ ∀ r, 3 ≤ r → r < q → ∀ J : X.Jasmine r, ∃ i, J.Foldable i

end TwoComplex

/-- Proposition 4.3. The bound `N` is for the number of oriented edges at a vertex, for the number
of faces at a vertex, and for the perimeters of the faces. -/
def Proposition_4_3 : Prop :=
  ∀ (V : Type u) (Y : TwoComplex V) (hY : Y.IsSimplyConnected), Y.HodaC 4 → Y.HodaT 4 →
    (∃ N : ℕ, (∀ v, {d | Y.src d = v}.encard ≤ N) ∧
      (∀ v, {f | ∃ k, Y.src (Y.bd f k) = v}.encard ≤ N) ∧ ∀ f, Y.len f ≤ N) →
    CancellationConclusion Y.graph hY.1

end PropA
