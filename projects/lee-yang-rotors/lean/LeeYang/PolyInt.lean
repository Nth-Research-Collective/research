import LeeYang.MainThm

/-! Integrals that are polynomials in a parameter. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- `F z s` is a polynomial in `z` with coefficients that are continuous in `s`. -/
def PolyC {X : Type*} [TopologicalSpace X] (F : ℂ → X → ℂ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → X → ℂ), (∀ k, Continuous (c k)) ∧ ∀ z s, F z s = ∑ k ∈ range N, z ^ k * c k s

section
variable {X : Type*} [TopologicalSpace X]

theorem PolyC.congr {F G : ℂ → X → ℂ} (h : PolyC F) (hG : ∀ z s, G z s = F z s) : PolyC G := by
  obtain ⟨N, c, h1, h2⟩ := h
  exact ⟨N, c, h1, fun z s => (hG z s).trans (h2 z s)⟩

theorem polyC_const {a : X → ℂ} (ha : Continuous a) : PolyC fun _ s => a s :=
  ⟨1, fun _ => a, fun _ => ha, fun z s => by simp⟩

theorem polyC_lin {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) :
    PolyC fun z s => a s + z * b s :=
  ⟨2, fun k => if k = 0 then a else b, fun k => by dsimp only; split_ifs <;> assumption,
    fun z s => by simp [sum_range_succ]⟩

theorem PolyC.mul {F G : ℂ → X → ℂ} (hF : PolyC F) (hG : PolyC G) :
    PolyC fun z s => F z s * G z s := by
  obtain ⟨N, c, h1, h2⟩ := hF
  obtain ⟨N', c', h1', h2'⟩ := hG
  refine ⟨N + N', fun k s => ∑ p ∈ (range N ×ˢ range N').filter (fun p => p.1 + p.2 = k),
    c p.1 s * c' p.2 s, fun k => continuous_finsetSum _ fun p _ => (h1 _).mul (h1' _), ?_⟩
  intro z s
  show F z s * G z s = _
  rw [h2, h2', sum_mul_sum, ← sum_product']
  simp only [mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := range N ×ˢ range N') (t := range (N + N'))
    (g := fun p => p.1 + p.2) (fun p hp => by
      rw [mem_product, mem_range, mem_range] at hp; exact mem_range.2 (by omega))]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.1 hp).2, pow_add]; ring

theorem polyC_prod {ι : Type*} (t : Finset ι) {F : ι → ℂ → X → ℂ} (h : ∀ i ∈ t, PolyC (F i)) :
    PolyC fun z s => ∏ i ∈ t, F i z s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (polyC_const (a := fun _ => 1) continuous_const).congr fun z s => by simp
  | insert a t ha ih =>
    exact ((h a (mem_insert_self a t)).mul (ih fun i hi => h i (mem_insert_of_mem hi))).congr
      fun z s => by rw [prod_insert ha]

theorem PolyC.pow {F : ℂ → X → ℂ} (h : PolyC F) (k : ℕ) : PolyC fun z s => F z s ^ k :=
  (polyC_prod (range k) fun _ _ => h).congr fun z s => by simp
end

/-- The integral over the spins is a polynomial. -/
theorem PolyC.integral {F : ℂ → (V → Sph m) → ℂ} (h : PolyC F) :
    ∃ p : Polynomial ℂ, ∀ z, p.eval z = ∫ s, F z s ∂(Measure.pi fun _ : V => sigma m) := by
  obtain ⟨N, c, h1, h2⟩ := h
  refine ⟨∑ k ∈ range N, Polynomial.C (∫ s, c k s ∂(Measure.pi fun _ : V => sigma m)) *
    Polynomial.X ^ k, fun z => ?_⟩
  simp only [h2]
  rw [integral_finsetSum _ fun k _ => (integrable_spins (h1 k)).const_mul _, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]; simp; ring

end LeeYang
