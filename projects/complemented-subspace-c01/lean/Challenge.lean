import Mathlib

/-!
# A negative answer to the complemented subspace problem for `C[0,1]`: definitions and statements

This file holds the definitions and the full statements of all numbered results of the paper
(https://doi.org/10.5281/zenodo.25671392). It contains no proofs. The numbers are those of the paper.

Conventions.
* `𝕜` is `ℝ` or `ℂ` (`RCLike 𝕜`). Each statement about scalars is proved for both fields.
* The paper uses `ℕ = {1, 2, …}`. Basis indices have type `ℕ+`. Labels have type `ℕ∞` with the
  explicit condition `1 ≤ p`, so that they range over `{1, 2, …, ∞}`.
* Slots of a vertex with `n` slots are numbered by `Fin n`, that is `0, …, n - 1`.
* `I` is the unit interval `[0,1]`.
-/

open MeasureTheory Topology Filter Set
open scoped unitInterval NNReal ENNReal ZeroAtInfty ComplexOrder

noncomputable section

namespace C01

universe u

/-! ## Banach space notions -/

section Banach

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Reflexive: the canonical map into the bidual is onto. -/
def IsReflexiveSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)

/-- The dual space, with its norm topology, is separable. -/
def HasSeparableDual (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)

variable {𝕜} {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The finite regular scalar Borel measure `ν` on `K` represents the functional `φ` on `C(K)`:
`φ f = ∫ f dν` for all `f`. Here `ν.variation` is the total variation measure `|ν|`. -/
def Represents [MeasurableSpace K] (ν : VectorMeasure K 𝕜) (φ : StrongDual 𝕜 C(K, 𝕜)) : Prop :=
  IsFiniteMeasure ν.variation ∧ ν.variation.Regular ∧
    ∀ f : C(K, 𝕜), φ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν]

/-- `φ ∈ ℓ₁(D)`: the functional `φ` on `C(K)` is given by a finite regular scalar Borel measure `ν`
with `|ν|(K \ D) = 0`. -/
def CarriedBy (D : Set K) (φ : StrongDual 𝕜 C(K, 𝕜)) : Prop :=
  letI : MeasurableSpace K := borel K
  ∃ ν : VectorMeasure K 𝕜, Represents ν φ ∧ ν.variation Dᶜ = 0

/-- A strongly continuous contraction semigroup `(A_s)_{s ≥ 0}` with `A_0 = I`. -/
structure IsContractionSemigroup {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (A : ℝ≥0 → B →L[𝕜] B) : Prop where
  zero : A 0 = ContinuousLinearMap.id 𝕜 B
  add : ∀ s t, A (s + t) = (A s).comp (A t)
  norm_le : ∀ s, ‖A s‖ ≤ 1
  continuous : ∀ x, Continuous fun s => A s x

/-- A strongly continuous semigroup of positive unital contractions on `C(K)`. -/
structure IsMarkovSemigroup (A : ℝ≥0 → C(K, 𝕜) →L[𝕜] C(K, 𝕜)) : Prop
    extends IsContractionSemigroup A where
  positive : ∀ t f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ A t f x
  unital : ∀ t, A t 1 = 1

end Banach

/-! ## Theorems 1 and 2 -/

section Main

variable {𝕜 : Type} [RCLike 𝕜]

/-- The properties of the projection `P` on `C[0,1]` listed in Theorem 1. -/
structure IsMainProjection (P : C(I, 𝕜) →L[𝕜] C(I, 𝕜)) : Prop where
  /-- `P` is a projection. -/
  idem : P.comp P = P
  /-- (1) One countable set carries the range of the adjoint `P^*`. -/
  carrier : ∃ D : Set I, D.Countable ∧ ∀ φ : StrongDual 𝕜 C(I, 𝕜), CarriedBy D (φ.comp P)
  /-- (2) The range contains a closed infinite-dimensional reflexive subspace with an unconditional
  basis. -/
  reflexive : ∃ X : Submodule 𝕜 C(I, 𝕜), X ≤ P.toLinearMap.range ∧ IsClosed (X : Set C(I, 𝕜)) ∧
    ¬ FiniteDimensional 𝕜 X ∧ IsReflexiveSpace 𝕜 X ∧ Nonempty (UnconditionalSchauderBasis ℕ 𝕜 X)
  /-- The dual of the range is separable. -/
  separable_dual : HasSeparableDual 𝕜 P.toLinearMap.range
  /-- The range is not isomorphic to `C(K)` for any compact Hausdorff space `K`. -/
  not_iso : ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K],
    IsEmpty (P.toLinearMap.range ≃L[𝕜] C(K, 𝕜))

variable (𝕜)

/-- Theorem 1 over the field `𝕜`. -/
def Theorem1 : Prop := ∃ P : C(I, 𝕜) →L[𝕜] C(I, 𝕜), IsMainProjection.{u} P

/-- Theorem 2 over the field `𝕜`. -/
def Theorem2 : Prop :=
  ∃ P : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜), IsMarkovSemigroup P ∧
    ∃ D' : Set I, D'.Countable ∧
    ∃ X : Submodule 𝕜 C(I, 𝕜), IsClosed (X : Set C(I, 𝕜)) ∧ ¬ FiniteDimensional 𝕜 X ∧
      IsReflexiveSpace 𝕜 X ∧
      ∀ t : ℝ≥0, 0 < t →
        (∀ φ : StrongDual 𝕜 C(I, 𝕜), CarriedBy D' (φ.comp (P t))) ∧
        (P t - (Real.exp (-t) : 𝕜) • ContinuousLinearMap.id 𝕜 C(I, 𝕜)).toLinearMap.ker = X

end Main

/-! ## Section 2: a projection from time averages -/

section Averages

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedSpace ℝ B]

/-- `T_j x = (1 / t_j) ∫_0^{t_j} A_s x ds` with `t_j = 2 ^ j`. -/
def timeAverage (A : ℝ≥0 → B →L[𝕜] B) (j : ℤ) (x : B) : B :=
  ((2 : ℝ) ^ j)⁻¹ • ∫ s in (0 : ℝ)..(2 : ℝ) ^ j, A s.toNNReal x

/-- `H_j x = (x - A_{t_j} x) / 2` with `t_j = 2 ^ j`. -/
def halfDifference (A : ℝ≥0 → B →L[𝕜] B) (j : ℤ) (x : B) : B :=
  (2 : ℝ)⁻¹ • (x - A ((2 : ℝ≥0) ^ j) x)

/-- `Q` is the operator on `c₀(ℤ, B)` with the matrix `Q_{jk} = √(t_j / t_k) T_j H_k`. -/
def IsAverageMatrix (A : ℝ≥0 → B →L[𝕜] B) (Q : C₀(ℤ, B) →L[𝕜] C₀(ℤ, B)) : Prop :=
  ∀ (h : C₀(ℤ, B)) (j : ℤ),
    HasSum (fun k : ℤ => √((2 : ℝ) ^ j / (2 : ℝ) ^ k) • timeAverage A j (halfDifference A k (h k)))
      (Q h j)

end Averages

/-- Proposition 3. -/
def Proposition3 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B] [NormedSpace ℝ B]
    [IsScalarTower ℝ 𝕜 B] (A : ℝ≥0 → B →L[𝕜] B), IsContractionSemigroup A →
    ∃ Q : C₀(ℤ, B) →L[𝕜] C₀(ℤ, B), IsAverageMatrix A Q ∧ Q.comp Q = Q ∧ ‖Q‖ ≤ 3 + 2 * √2 ∧
      ∀ E : Submodule 𝕜 B, IsClosed (E : Set B) →
        (∀ s : ℝ≥0, ∀ x ∈ E, A s x = (Real.exp (-s) : 𝕜) • x) →
        ∃ F : Submodule 𝕜 C₀(ℤ, B), F ≤ Q.toLinearMap.range ∧ Nonempty (E ≃L[𝕜] F)

/-- Lemma 4. -/
def Lemma4 (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (Ω : Type u) [TopologicalSpace Ω] [CompactSpace Ω] [TopologicalSpace.MetrizableSpace Ω]
    [Nonempty Ω], TopologicalSpace.IsTopologicalBasis {s : Set Ω | IsClopen s} →
    ∀ A : ℝ≥0 → C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜), IsContractionSemigroup A →
    ∀ Df : Set Ω, Df.Countable →
    (∀ s : ℝ≥0, 0 < s → ∀ μ : StrongDual 𝕜 C(Ω, 𝕜), CarriedBy Df (μ.comp (A s))) →
    ∀ Q : C₀(ℤ, C(Ω, 𝕜)) →L[𝕜] C₀(ℤ, C(Ω, 𝕜)), IsAverageMatrix A Q →
    ∃ (J : Q.toLinearMap.range →ₗᵢ[𝕜] C(I, 𝕜)) (P : C(I, 𝕜) →L[𝕜] C(I, 𝕜)),
      P.comp P = P ∧ P.toLinearMap.range = J.toLinearMap.range ∧
      ∃ D : Set I, D.Countable ∧ ∀ φ : StrongDual 𝕜 C(I, 𝕜), CarriedBy D (φ.comp P)

/-! ## Section 3: ordered trees -/

/-- `b_p = 2 ^ (-p - 2)` for finite `p`, and `b_∞ = 0`. -/
def gainExponent : ℕ∞ → ℝ
  | ⊤ => 0
  | (p : ℕ) => (2 : ℝ) ^ (-(p : ℝ) - 2)

/-- `g_p(n) = min (n ^ {b_p}, 1 + log n)`. -/
def gain (p : ℕ∞) (n : ℕ) : ℝ := min ((n : ℝ) ^ gainExponent p) (1 + Real.log n)

/-- `a_p(n) = g_p(n) / n`. -/
def slotWeight (p : ℕ∞) (n : ℕ) : ℝ := gain p n / n

/-- Finite trees: empty, a signed leaf `± e_i^*` (`true` is the sign `+`), or an internal vertex with
a label `p` and `n` ordered slots, each of which holds a tree. A subtree without leaves plays the role
of the empty tree: the functional, the support and the code below do not see it. -/
inductive Tree : Type
  | empty : Tree
  | leaf (sign : Bool) (i : ℕ+) : Tree
  | node (p : ℕ∞) (n : ℕ) (child : Fin n → Tree) : Tree

namespace Tree

/-- The support: the set of leaf indices. -/
def support : Tree → Set ℕ+
  | empty => ∅
  | leaf _ i => {i}
  | node _ _ c => ⋃ j, (c j).support

/-- The rules of Section 3. At an internal vertex: the label is in `{1, 2, …, ∞}` and there are
`n ≥ 2` slots; (1) the children have successive supports; (2) an internal child has label
`r ≥ p + 1`, and `r` exceeds every index in every earlier slot. `𝒲 = {u | u.Admissible}`. -/
def Admissible : Tree → Prop
  | empty => True
  | leaf _ _ => True
  | node p n c => 1 ≤ p ∧ 2 ≤ n ∧ (∀ j, (c j).Admissible) ∧
      (∀ j k, j < k → ∀ i ∈ (c j).support, ∀ i' ∈ (c k).support, i < i') ∧
      (∀ k r m d, c k = node r m d →
        p + 1 ≤ r ∧ ∀ j < k, ∀ i ∈ (c j).support, (((i : ℕ+) : ℕ) : ℕ∞) < r)

/-- The functional `f_u` of a tree `u`: a leaf evaluates a coordinate with its sign, and a vertex
takes `a_p(n)` times the sum over its children. -/
def eval : Tree → (ℕ+ → ℝ) → ℝ
  | empty, _ => 0
  | leaf s i, x => if s then x i else -x i
  | node p n c, x => slotWeight p n * ∑ j, (c j).eval x

end Tree

/-- The norm `‖x‖ = sup_{u ∈ 𝒲} |f_u(x)|` on real `c₀₀`. -/
def treeNorm (x : ℕ+ →₀ ℝ) : ℝ := ⨆ u : {u : Tree // u.Admissible}, |u.1.eval x|

/-- Lemma 5. Every sequence of successive normalized finite blocks has finite subsums of arbitrarily
large norm. -/
def Lemma5 : Prop :=
  ∀ x : ℕ → ℕ+ →₀ ℝ, (∀ k, treeNorm (x k) = 1) →
    (∀ k, ∀ i ∈ (x k).support, ∀ i' ∈ (x (k + 1)).support, i < i') →
    ∀ M : ℝ, ∃ S : Finset ℕ, M < treeNorm (∑ k ∈ S, x k)

/-! ## Section 4: codes and the process -/

/-- A word: a sign and a list of pairs `(n, j)` (arity, slot taken), together with the labels along the
list. The pairs form the discrete part. The labels range over the compact space `ℕ∞ ^ k`. -/
abbrev Word : Type := Σ s : Bool × List (ℕ × ℕ), (Fin s.2.length → ℕ∞)

/-- The one-point compactification of the disjoint sum of the components. The extra point `∞`
is the point `∂` of the paper: absence. -/
abbrev Letter : Type := OnePoint Word

/-- Put a triple `(n, j, p)` in front of a word. -/
def Word.cons (n j : ℕ) (p : ℕ∞) (w : Word) : Word := ⟨(w.1.1, (n, j) :: w.1.2), Fin.cons p w.2⟩

/-- The product of the sign and of the weights `a_p(n)` along a word. -/
def Word.weight (w : Word) : ℝ :=
  (if w.1.1 then 1 else -1) * ∏ k, slotWeight (w.2 k) (w.1.2.get k).1

open Classical in
/-- The code of a tree: at an index `i` of a leaf it is the word of the path from the root to this leaf,
and at an absent index it is `∂`. In an admissible tree an index occurs at most once. -/
def Tree.code : Tree → ℕ+ → Letter
  | .empty, _ => OnePoint.infty
  | .leaf s i, i' => if i' = i then ((⟨(s, []), Fin.elim0⟩ : Word) : Letter) else OnePoint.infty
  | .node p n c, i =>
      if h : ∃ j, (c j).code i ≠ OnePoint.infty then
        OnePoint.map (Word.cons n h.choose p) ((c h.choose).code i)
      else OnePoint.infty

/-- `D_f`: the codes of finite trees. -/
def finiteCodes : Set (ℕ+ → Letter) := Tree.code '' {u | u.Admissible}

/-- `Ω`: the closure of `D_f` in the compact space `L ^ ℕ`. -/
def Omega : Set (ℕ+ → Letter) := closure finiteCodes

instance : CompactSpace Omega := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- `D_f` as a subset of `Ω`. -/
def Df : Set Omega := {u | (u : ℕ+ → Letter) ∈ finiteCodes}

/-- The coordinate function `F_i`: zero at absence, otherwise the sign times the product of the
weights along the word. -/
def coordF (i : ℕ+) (u : ℕ+ → Letter) : ℝ := (u i).elim 0 Word.weight

/-- `F_i^+ = (|F_i| + F_i) / 2`. -/
def coordPos (i : ℕ+) (u : ℕ+ → Letter) : ℝ := (|coordF i u| + coordF i u) / 2

/-- `F_i^- = (|F_i| - F_i) / 2`. -/
def coordNeg (i : ℕ+) (u : ℕ+ → Letter) : ℝ := (|coordF i u| - coordF i u) / 2

/-- `1 - g_p(⌊n / 2⌋) / g_p(n)`: the loss `d_p(n)` of a vertex. -/
def loss (p : ℕ∞) (n : ℕ) : ℝ := 1 - gain p (n / 2) / gain p n

namespace Tree

/-- Keep the slots chosen by the increasing map `e : Fin m → Fin n`. For `m = 1` the retained child
replaces the vertex. -/
def keep (p : ℕ∞) {n m : ℕ} (c : Fin n → Tree) (e : Fin m ↪o Fin n) : Tree :=
  if h : m = 1 then c (e ⟨0, by omega⟩) else node p m (c ∘ e)

/-- The jumps of the finite chain from a tree, as a list of pairs (rate, new tree). The number `l` is
the sum of the losses `d_p(n)` at the vertices above the present subtree.
* A leaf is erased at the rate `κ = 1 - l`.
* A vertex with `n` slots rings at rate one. Then a uniformly chosen `⌊n / 2⌋`-subset of its slots is
  retained, in order. The increasing maps `Fin ⌊n / 2⌋ → Fin n` correspond to these subsets.
* All jumps inside a child are jumps of the tree. -/
def jumps : ℝ → Tree → List (ℝ × Tree)
  | _, empty => []
  | l, leaf _ _ => [(1 - l, empty)]
  | l, node p n c =>
      (Finset.univ : Finset (Fin (n / 2) ↪o Fin n)).toList.map
          (fun e => ((Fintype.card (Fin (n / 2) ↪o Fin n) : ℝ)⁻¹, keep p c e)) ++
        (List.finRange n).flatMap fun j =>
          (jumps (l + loss p n) (c j)).map fun q => (q.1, node p n (Function.update c j q.2))

end Tree

section Chain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The generator of the finite chain: `(G h)(u) = ∑ rate * (h(new tree) - h(u))` over the jumps. -/
def generator (h : Tree → V) (u : Tree) : V := ((u.jumps 0).map fun q => q.1 • (h q.2 - h u)).sum

/-- The expectation of `h` at time `t` for the finite chain started at `u`: `(e^{tG} h)(u)`. -/
def expectation (t : ℝ) (h : Tree → V) (u : Tree) : V :=
  ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • (generator^[k] h) u

end Chain

section Process

variable {𝕜 : Type} [RCLike 𝕜]

open Classical in
/-- A function on `Ω` as a function of trees, through the code. -/
def onTrees (h : C(Omega, 𝕜)) (u : Tree) : 𝕜 := if hu : u.code ∈ Omega then h ⟨u.code, hu⟩ else 0

/-- `A_t` extends the finite chain: `(A_t h)(u)` is the expectation of `h` at time `t` from `u`, for
every finite tree `u`. -/
def IsTreeSemigroup (A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜)) : Prop :=
  ∀ (t : ℝ≥0) (h : C(Omega, 𝕜)) (u : Tree), u.Admissible →
    onTrees (A t h) u = expectation t (onTrees h) u

open Classical in
/-- The restriction of a code to a list of indices: all other indices become absent. -/
def restrictCode (J : Finset ℕ+) (u : ℕ+ → Letter) : ℕ+ → Letter :=
  fun i => if i ∈ J then u i else OnePoint.infty

variable (𝕜)

/-- Lemma 6. The operators of the finite chain extend, in exactly one way, to operators on `C(Ω)`.
They form a strongly continuous semigroup of positive unital contractions. For every starting code `u`
and every finite list `J`, the restriction of `u` to `J` is the code of a finite tree `w`, and the
expectation of a function of the words with indices in `J` is that of the finite chain from `w`. -/
def Lemma6 : Prop :=
  ∃ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsTreeSemigroup A ∧
    (∀ A', IsTreeSemigroup A' → A' = A) ∧ IsMarkovSemigroup A ∧
    ∀ (u : Omega) (J : Finset ℕ+),
      (∃ w : Tree, w.Admissible ∧ w.code = restrictCode J u) ∧
      ∀ w : Tree, w.Admissible → w.code = restrictCode J u →
        ∀ (t : ℝ≥0) (h : C(Omega, 𝕜)),
          (∀ v v' : Omega, (∀ i ∈ J, (v : ℕ+ → Letter) i = (v' : ℕ+ → Letter) i) → h v = h v') →
          A t h u = expectation t (onTrees h) w

/-- Lemma 7. -/
def Lemma7 : Prop :=
  Df.Countable ∧
  ∀ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsTreeSemigroup A →
    ∀ t : ℝ≥0, 0 < t → ∀ μ : StrongDual 𝕜 C(Omega, 𝕜), CarriedBy Df (μ.comp (A t))

/-! ## Section 5: reflexivity -/

/-- `E`: the closed span of the coordinate functions `F_i` in `C(Ω)`. For real scalars this is the
completion of `c₀₀` in the tree norm, by `CoordinateNorm` below. -/
def E : Submodule 𝕜 C(Omega, 𝕜) :=
  (Submodule.span 𝕜 {h | ∃ i, ∀ u : Omega, h u = (coordF i u : 𝕜)}).topologicalClosure

/-- The identification of `E` in Section 4: the functions `F_i` are continuous on `Ω`, and
`‖∑ x_i F_i‖ = ‖x‖` for real finite vectors `x`. -/
def CoordinateNorm : Prop :=
  ∃ F : ℕ+ → C(Omega, ℝ), (∀ i u, F i u = coordF i u) ∧
    ∀ x : ℕ+ →₀ ℝ, ‖x.sum fun i a => a • F i‖ = treeNorm x

variable {𝕜} in
/-- A basis `(e_i)` is shrinking: `∑_{i ≤ n} λ(e_i) e_i^* → λ` in norm for each functional `λ`. -/
def IsShrinking {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : UnconditionalSchauderBasis ℕ+ 𝕜 X) : Prop :=
  ∀ lam : StrongDual 𝕜 X,
    Tendsto (fun n : ℕ+ => ∑ i ∈ Finset.Iic n, lam (b i) • b.coord i) atTop (𝓝 lam)

variable {𝕜} in
/-- A basis is boundedly complete: bounded partial sums converge. -/
def IsBoundedlyComplete {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : UnconditionalSchauderBasis ℕ+ 𝕜 X) : Prop :=
  ∀ a : ℕ+ → 𝕜, (∃ M : ℝ, ∀ n : ℕ+, ‖∑ i ∈ Finset.Iic n, a i • b i‖ ≤ M) →
    ∃ x : X, Tendsto (fun n : ℕ+ => ∑ i ∈ Finset.Iic n, a i • b i) atTop (𝓝 x)

/-- Proposition 8. The coordinate functions `F_i` form a normalized unconditional basis of `E`, which is
shrinking and boundedly complete, and `E` is reflexive. -/
def Proposition8 : Prop :=
  ∃ b : UnconditionalSchauderBasis ℕ+ 𝕜 (E 𝕜),
    (∀ (i : ℕ+) (u : Omega), (b i : C(Omega, 𝕜)) u = (coordF i u : 𝕜)) ∧ (∀ i, ‖b i‖ = 1) ∧
    IsShrinking b ∧ IsBoundedlyComplete b ∧ IsReflexiveSpace 𝕜 (E 𝕜)

/-- Lemma 9. -/
def Lemma9 : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Countable K],
    ¬ ∃ F : Submodule 𝕜 C(K, 𝕜), Nonempty (E 𝕜 ≃L[𝕜] F)

end Process

/-- `P` is a projection from the proof of Theorem 1: `A` is the semigroup of Lemma 6, `Q` is the projection
of Proposition 3 for `A`, and `P` is a projection of `C[0,1]` onto an isometric copy of the range of `Q`,
with one countable carrier for the range of its adjoint, as in Lemma 4. The range of `P` is the space `Z`. -/
def IsConstructedProjection {𝕜 : Type} [RCLike 𝕜] (P : C(I, 𝕜) →L[𝕜] C(I, 𝕜)) : Prop :=
  ∃ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsTreeSemigroup A ∧
  ∃ Q : C₀(ℤ, C(Omega, 𝕜)) →L[𝕜] C₀(ℤ, C(Omega, 𝕜)), IsAverageMatrix A Q ∧
  ∃ J : Q.toLinearMap.range →ₗᵢ[𝕜] C(I, 𝕜),
    P.comp P = P ∧ P.toLinearMap.range = J.toLinearMap.range ∧
    ∃ D : Set I, D.Countable ∧ ∀ φ : StrongDual 𝕜 C(I, 𝕜), CarriedBy D (φ.comp P)

/-- Corollary 10. The real range `Z` is not isomorphic to any Banach lattice. In full: a projection from the
proof of Theorem 1 exists over `ℝ`, and each such projection has all properties of Theorem 1 and a range that
is not isomorphic to any Banach lattice. -/
def Corollary10 : Prop :=
  (∃ P : C(I, ℝ) →L[ℝ] C(I, ℝ), IsConstructedProjection P) ∧
  ∀ P : C(I, ℝ) →L[ℝ] C(I, ℝ), IsConstructedProjection P → IsMainProjection.{u} P ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
      [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X],
      IsEmpty (P.toLinearMap.range ≃L[ℝ] X)

/-! ## Section 6: the whole eigenspace -/

section Eigenspace

variable (𝕜 : Type) [RCLike 𝕜]

/-- `Y`: the closed span of all functions `F_i^+` and `F_i^-`. -/
def Y : Submodule 𝕜 C(Omega, 𝕜) :=
  (Submodule.span 𝕜 {h | ∃ i, (∀ u : Omega, h u = (coordPos i u : 𝕜)) ∨
    ∀ u : Omega, h u = (coordNeg i u : 𝕜)}).topologicalClosure

/-- Proposition 11. -/
def Proposition11 : Prop :=
  ∀ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsTreeSemigroup A →
    (∀ t : ℝ≥0, 0 < t →
      (A t - (Real.exp (-t) : 𝕜) • ContinuousLinearMap.id 𝕜 C(Omega, 𝕜)).toLinearMap.ker = Y 𝕜) ∧
    Nonempty (Y 𝕜 ≃L[𝕜] E 𝕜 × E 𝕜)

end Eigenspace

/-! ## Section 7: the process on the interval -/

/-- The set `F_m = F ∪ {y_1, …, y_m}`. -/
def stage (F : Set I) (y : ℕ → I) (m : ℕ) : Set I := F ∪ {x | ∃ k, 1 ≤ k ∧ k ≤ m ∧ x = y k}

/-- `(a, b)` is a gap of `S`: its endpoints are in `S`, and no point of `S` is between them. -/
def IsGap (S : Set I) (a b : I) : Prop := a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ S, ¬ (a < x ∧ x < b)

/-- An embedding `ι` of `Ω` onto a closed set `F ⊆ [0,1]` that contains `0` and `1`, together with an
enumeration of the points that are inserted when all gaps are bisected repeatedly: `y_k` (`k ≥ 1`)
is the midpoint of a gap `(l_k, r_k)` of `F_{k-1}`, and each gap of each `F_m` is bisected later. -/
structure IsBisection (ι : Omega → I) (y l r : ℕ → I) : Prop where
  continuous : Continuous ι
  injective : Function.Injective ι
  zero_mem : 0 ∈ range ι
  one_mem : 1 ∈ range ι
  gap : ∀ k, 1 ≤ k → IsGap (stage (range ι) y (k - 1)) (l k) (r k)
  midpoint : ∀ k, 1 ≤ k → (y k : ℝ) = ((l k : ℝ) + r k) / 2
  exhaustive : ∀ m a b, IsGap (stage (range ι) y m) a b → ∃ k, m < k ∧ l k = a ∧ r k = b

/-- The code of the empty tree. -/
def IsEmptyCode (o : Omega) : Prop := ∀ i, (o : ℕ+ → Letter) i = OnePoint.infty

section Interval

variable {𝕜 : Type} [RCLike 𝕜]

/-- The prescription of Section 7 for the values `R t x` (`x ∈ F_* = F ∪ {y_1, y_2, …}`) of `P_t h`:
on `F` these are the values of `A_t (h|_F)`, and at `y_k`, with `λ = 2 ^ k` and `a = 1 + λ`,
`R t y_k = e^{-a t} h(y_k) + ∫_0^t e^{-a s} (λ (R (t - s) l_k + R (t - s) r_k) / 2 + h(o)) ds`. -/
def IsPrescription (A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜)) (ι : C(Omega, I)) (y l r : ℕ → I)
    (o : Omega) (h : C(I, 𝕜)) (R : ℝ≥0 → I → 𝕜) : Prop :=
  (∀ t u, R t (ι u) = A t (h.comp ι) u) ∧
  ∀ k, 1 ≤ k → ∀ t : ℝ≥0,
    R t (y k) = (Real.exp (-(1 + 2 ^ k) * t) : 𝕜) * h (y k) +
      ∫ s in (0 : ℝ)..t, (Real.exp (-(1 + 2 ^ k) * s) : 𝕜) *
        (2 ^ k * ((R (t - s.toNNReal) (l k) + R (t - s.toNNReal) (r k)) / 2) + h (ι o))

variable (𝕜)

/-- Lemma 12. The prescription on `F_*` extends to a strongly continuous semigroup of positive unital
contractions on `C[0,1]`. -/
def Lemma12 : Prop :=
  ∀ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsTreeSemigroup A →
  ∀ (ι : C(Omega, I)) (y l r : ℕ → I), IsBisection ι y l r →
  ∀ o : Omega, IsEmptyCode o →
    ∃ P : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜), IsMarkovSemigroup P ∧
      ∀ h : C(I, 𝕜), IsPrescription A ι y l r o h fun t x => P t h x

end Interval

end C01
