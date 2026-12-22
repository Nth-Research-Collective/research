import LeeYang.GraceThm

/-! Integration of several spins, one at a time. -/

open MvPolynomial Finset Filter Topology MeasureTheory

namespace LeeYang

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

/-- Points of the homogeneous coordinate space of one spin. -/
abbrev Pt (m : ℕ) := Option (Fin (m + 2)) → ℂ

/-- `F` is a finite sum of products of functions of single spins, homogeneous of degree `n x` in
the spin at `x`. -/
def Rep (n : V → ℕ) (F : (V → Pt m) → ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℂ) (P : κ → V → PolyS m),
    (∀ k x, (P k x).IsHomogeneous (n x)) ∧ ∀ y, F y = ∑ k, c k * ∏ x, eval (y x) (P k x)

theorem Rep.congr {n n' : V → ℕ} {F F' : (V → Pt m) → ℂ} (h : Rep n F) (hn : n = n')
    (hF : ∀ y, F' y = F y) : Rep n' F' := by
  subst hn
  obtain ⟨κ, i, c, P, h1, h2⟩ := h
  exact ⟨κ, i, c, P, h1, fun y => (hF y).trans (h2 y)⟩

theorem rep_const (c : ℂ) : Rep (V := V) (m := m) 0 fun _ => c :=
  ⟨Unit, inferInstance, fun _ => c, fun _ _ => 1, fun _ _ => isHomogeneous_one _ _, fun y => by simp⟩

theorem Rep.mul {n n' : V → ℕ} {F F' : (V → Pt m) → ℂ} (h : Rep n F) (h' : Rep n' F') :
    Rep (n + n') fun y => F y * F' y := by
  obtain ⟨κ, i, c, P, h1, h2⟩ := h
  obtain ⟨κ', i', c', P', h1', h2'⟩ := h'
  refine ⟨κ × κ', inferInstance, fun k => c k.1 * c' k.2, fun k x => P k.1 x * P' k.2 x,
    fun k x => (h1 _ _).mul (h1' _ _), fun y => ?_⟩
  simp only [h2, h2', map_mul, prod_mul_distrib, sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Rep.add {n : V → ℕ} {F F' : (V → Pt m) → ℂ} (h : Rep n F) (h' : Rep n F') :
    Rep n fun y => F y + F' y := by
  obtain ⟨κ, i, c, P, h1, h2⟩ := h
  obtain ⟨κ', i', c', P', h1', h2'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim P P', ?_, fun y => ?_⟩
  · rintro (k | k) x
    · exact h1 k x
    · exact h1' k x
  · simp [h2, h2', Fintype.sum_sum_type]

theorem Rep.smul {n : V → ℕ} {F : (V → Pt m) → ℂ} (h : Rep n F) (a : ℂ) :
    Rep n fun y => a * F y :=
  ((rep_const a).mul h).congr (zero_add _) fun _ => rfl

theorem rep_sum {ι : Type*} (s : Finset ι) {n : V → ℕ} {F : ι → (V → Pt m) → ℂ}
    (h : ∀ i ∈ s, Rep n (F i)) (h0 : s.Nonempty) : Rep n fun y => ∑ i ∈ s, F i y := by
  classical
  induction h0 using Finset.Nonempty.cons_induction with
  | singleton a => exact (h a (mem_singleton_self a)).congr rfl fun y => by simp
  | cons a s ha hs ih =>
    exact ((h a (mem_cons_self a s)).add (ih fun i hi => h i (mem_cons_of_mem hi))).congr rfl
      fun y => by rw [sum_cons]

theorem rep_prod {ι : Type*} (s : Finset ι) {n : ι → V → ℕ} {F : ι → (V → Pt m) → ℂ}
    (h : ∀ i ∈ s, Rep (n i) (F i)) : Rep (∑ i ∈ s, n i) fun y => ∏ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (rep_const 1).congr (by simp) fun y => by simp
  | insert a s ha ih =>
    exact ((h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))).congr
      (by rw [sum_insert ha]) fun y => by rw [prod_insert ha]

theorem Rep.pow {n : V → ℕ} {F : (V → Pt m) → ℂ} (h : Rep n F) (k : ℕ) :
    Rep (k • n) fun y => F y ^ k :=
  (rep_prod (range k) fun _ _ => h).congr (by simp) fun y => by simp

theorem rep_single (x : V) {d : ℕ} {P : PolyS m} (hP : P.IsHomogeneous d) :
    Rep (Pi.single x d) fun y => eval (y x) P := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ z => if z = x then P else 1, ?_, ?_⟩
  · intro _ z
    by_cases h : z = x
    · subst h; simpa using hP
    · simpa [h] using isHomogeneous_one (Option (Fin (m + 2))) ℂ
  · intro y
    rw [Fintype.sum_unique, one_mul, prod_eq_single x]
    · simp
    · intro z _ h; simp [h]
    · simp

/-- Substitution of a linear map in every spin. -/
theorem Rep.subst {n : V → ℕ} {F : (V → Pt m) → ℂ} (h : Rep n F)
    (T : Option (Fin (m + 2)) → PolyS m) (hT : ∀ o, (T o).IsHomogeneous 1) :
    Rep n fun y => F fun x o => eval (y x) (T o) := by
  obtain ⟨κ, i, c, P, h1, h2⟩ := h
  refine ⟨κ, i, c, fun k x => aeval T (P k x), fun k x => ?_, fun y => ?_⟩
  · simpa using (h1 k x).aeval T hT
  · simp only [h2, eval_aeval_mv]

theorem Rep.integral {n : V → ℕ} {F : (V → Pt m) → ℂ} {κ : Type} [Fintype κ] {c : κ → ℂ}
    {P : κ → V → PolyS m} (h : ∀ y, F y = ∑ k, c k * ∏ x, eval (y x) (P k x)) :
    ∫ s : V → Sph m, F (fun x => onSphere (s x)) ∂(Measure.pi fun _ => sigma m) =
      ∑ k, c k * ∏ x, mean m (P k x) := by
  simp only [h]
  have hi : ∀ k, Integrable (fun s : V → Sph m => c k * ∏ x, eval (onSphere (s x)) (P k x))
      (Measure.pi fun _ => sigma m) := fun k =>
    (Integrable.fintype_prod fun x => integrable_sph (continuous_eval_onSphere (P k x))).const_mul _
  rw [integral_finset_sum _ fun k _ => hi k]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun x s => eval (onSphere s) (P k x))

/-- Integrating the spins one by one. -/
theorem multi_grace {n : V → ℕ} {F : (V → Pt m) → ℂ} (h : Rep n F)
    (hz : ∀ q : V → Fin (m + 1) → ℂ, (∀ x, CBall (q x)) → F (fun x => Xq (q x)) ≠ 0) :
    ∫ s : V → Sph m, F (fun x => onSphere (s x)) ∂(Measure.pi fun _ => sigma m) ≠ 0 := by
  obtain ⟨κ, i, c, P, h1, h2⟩ := h
  rw [Rep.integral (n := n) h2]
  have key : ∀ A : Finset V, ∀ q : V → Fin (m + 1) → ℂ, (∀ x, CBall (q x)) →
      ∑ k, c k * ∏ x, (if x ∈ A then mean m (P k x) else eval (Xq (q x)) (P k x)) ≠ 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro q hq; simpa [← h2] using hz q hq
    | insert a A ha ih =>
      intro q hq
      let W : κ → ℂ := fun k => c k * ∏ x ∈ univ.erase a,
        (if x ∈ A then mean m (P k x) else eval (Xq (q x)) (P k x))
      let R : PolyS m := ∑ k, W k • P k a
      have hR : R.IsHomogeneous (n a) := IsHomogeneous.sum _ _ _ fun k _ => by
        rw [smul_eq_C_mul]; simpa using (isHomogeneous_C _ (W k)).mul (h1 k a)
      have hg := grace hR (fun q' hq' => by
        have h3 := ih (Function.update q a q') (fun x => by
          by_cases hx : x = a
          · subst hx; simpa using (lieNorm_le_one_iff q').1 hq'
          · simpa [hx] using hq x)
        convert h3 using 1
        simp only [R, map_sum, smul_eval, W]
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_prod_erase univ _ (mem_univ a), if_neg ha, Function.update_self, mul_assoc,
          mul_comm (∏ x ∈ univ.erase a, _)]
        congr 2
        refine prod_congr rfl fun x hx => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hx)])
      rw [← mean_apply] at hg
      convert hg using 1
      simp only [R, map_sum, map_smul, smul_eq_mul, W]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ a), if_pos (mem_insert_self a A), mul_assoc,
        mul_comm (∏ x ∈ univ.erase a, _)]
      congr 2
      refine prod_congr rfl fun x hx => ?_
      simp [ne_of_mem_erase hx]
  simpa using key univ (fun _ => 0) (fun _ => by simp [CBall])

end LeeYang
