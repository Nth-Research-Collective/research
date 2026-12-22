import SixDyadic

namespace SixRatUpper

open Challenge SixChallenge SixDyadic

private theorem coef_prim : Primrec coef := by
  unfold coef
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (-1 : ℤ))) (Primrec.const 4)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ))) (Primrec.const 2) (Primrec.const 1))

private theorem num_prim (r : ℕ) : Primrec (fun p : (ℕ × List ℕ) × Expr r => num p.1.1 p.1.2 p.2) := by
  let P := (ℕ × List ℕ) × Expr r
  have hl : Primrec₂ (fun (p : P) (_ : ℤ) => 2 * p.1.1) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hf : Primrec₂ (fun (p : P × List (Fin r × ℤ)) (q : ℕ × (Fin r × ℤ)) =>
      q.1 + p.1.1.2.getD q.2.1.val 0 * coef q.2.2) := by
    have hv : Primrec (fun x : (P × List (Fin r × ℤ)) × (ℕ × (Fin r × ℤ)) => x.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hi : Primrec (fun x : (P × List (Fin r × ℤ)) × (ℕ × (Fin r × ℤ)) => x.2.2.1.val) :=
      Primrec.fin_val.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hc : Primrec (fun x : (P × List (Fin r × ℤ)) × (ℕ × (Fin r × ℤ)) => x.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp ((Primrec.list_getD 0).comp hv hi) (coef_prim.comp hc))
  have hr : Primrec₂ (fun (p : P) (ts : List (Fin r × ℤ)) =>
      ts.foldl (fun a (i, c) => a + p.1.2.getD i.val 0 * coef c) 0) :=
    Primrec.list_foldl Primrec.snd (Primrec.const 0) hf
  exact (Primrec.sumCasesOn (Primrec.snd : Primrec fun p : P => p.2) hl hr).of_eq fun p =>
    by cases p.2 <;> rfl

private theorem step_prim (r : ℕ) : Primrec (fun p : Code r × Config × Bool => SixDyadic.step p.1 p.2.1 p.2.2) := by
  let P := Code r × Config × Bool
  have hrow : Primrec fun p : P => p.1[p.2.1.1]? :=
    Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have he : Primrec fun q : P × Row r => bif q.1.2.2 then q.2.2.1 else q.2.1 :=
    Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)
  have hval : Primrec fun q : P × Row r => q.1.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hnum : Primrec₂ fun (p : P × Row r) (e : Expr r) => num p.1.2.1.2.1 p.1.2.1.2.2 e :=
    (num_prim r).comp (Primrec.pair (hval.comp Primrec.fst) Primrec.snd)
  have hsome : Primrec₂ fun (p : P) (row : Row r) =>
      let e := bif p.2.2 then row.2.1 else row.1
      (e.1, 2 * p.2.1.2.1, e.2.map (num p.2.1.2.1 p.2.1.2.2)) :=
    Primrec.pair (Primrec.fst.comp he)
      (Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp hval))
        (Primrec.list_map (Primrec.snd.comp he) hnum))
  exact (Primrec.option_casesOn hrow (Primrec.fst.comp Primrec.snd) hsome).of_eq fun p =>
    by unfold SixDyadic.step; cases p.1[p.2.1.1]? <;> rfl

private theorem finish_prim (r : ℕ) : Primrec₂ (@finish r) := by
  let P := Code r × Config
  have hrow : Primrec fun p : P => p.1[p.2.1]? :=
    Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hv : Primrec fun p : P × Row r => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ho : Primrec fun p : P × Row r => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsome : Primrec₂ fun (p : P) (row : Row r) => (2 * p.2.2.1, num p.2.2.1 p.2.2.2 row.2.2) :=
    Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp hv))
      ((num_prim r).comp (Primrec.pair hv ho))
  exact (Primrec.option_casesOn hrow (Primrec.const (1, 0)) hsome).of_eq fun p =>
    by unfold finish; cases p.1[p.2.1]? <;> rfl

theorem cost_prim (r : ℕ) : Primrec₂ (@SixDyadic.cost r) := by
  have hf : Primrec₂ fun (p : Code r × List Bool) (s : Config × Bool) => SixDyadic.step p.1 s.1 s.2 :=
    (step_prim r).comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (finish_prim r).comp Primrec.fst
    (Primrec.list_foldl Primrec.snd (Primrec.const (init r)) hf)

def compare {r : ℕ} (A : Code r) (n : ℕ) (w : List Bool) : Bool :=
  let (den, value) := SixDyadic.cost A w
  decide (den ≤ n * value)

theorem compare_sound {r : ℕ} (A : Code r) (ha : Admissible A) (n : ℕ) (w : List Bool) :
    compare A n w = true ↔ 1 ≤ (n : ℚ) * costRat A w := by
  obtain ⟨hp, h⟩ := cost_sound A ha w
  have hn : (0 : ℚ) < (SixDyadic.cost A w).1 := by exact_mod_cast hp
  rw [← h, ← mul_div_assoc, le_div_iff₀ hn, one_mul]
  change decide ((SixDyadic.cost A w).1 ≤ n * (SixDyadic.cost A w).2) = true ↔ _
  exact decide_eq_true_iff.trans (by exact_mod_cast Iff.rfl)

def matrix {r : ℕ} (p : Code r × ℕ × ℕ) : Bool :=
  SixInteger.admissibleBool p.1 && decide (0 < p.2.1) &&
    Option.casesOn (Encodable.decode (α := List Bool) p.2.2) true (compare p.1 p.2.1)

theorem matrix_prim (r : ℕ) : Primrec (@matrix r) := by
  let P := Code r × ℕ × ℕ
  have hpos : Primrec (fun p : P => decide (0 < p.2.1)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)).decide
  have hdecode : Primrec fun p : P => Encodable.decode (α := List Bool) p.2.2 :=
    Primrec.decode.comp (Primrec.snd.comp Primrec.snd)
  have hcost : Primrec fun x : P × List Bool => SixDyadic.cost x.1.1 x.2 :=
    (cost_prim r).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hd : Primrec fun x : P × List Bool => x.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcmp : Primrec₂ fun (p : P) (w : List Bool) => compare p.1 p.2.1 w := by
    change Primrec fun x : P × List Bool => decide ((SixDyadic.cost x.1.1 x.2).1 ≤ x.1.2.1 * (SixDyadic.cost x.1.1 x.2).2)
    exact (Primrec.nat_le.comp (Primrec.fst.comp hcost) (Primrec.nat_mul.comp hd (Primrec.snd.comp hcost))).decide
  exact Primrec.and.comp (Primrec.and.comp ((SixInteger.prim_admissible r).comp Primrec.fst) hpos)
    (Primrec.option_casesOn hdecode (Primrec.const true) hcmp)

theorem numerator_sigma2 (r : ℕ) : IsSigma2 (fun A : Code r => Admissible A ∧ NumeratorOne A) := by
  refine ⟨matrix, (matrix_prim r).to_comp, fun A => ?_⟩
  constructor
  · rintro ⟨ha, d, hd, h⟩
    refine ⟨d, fun b => ?_⟩
    have ha' : SixInteger.admissibleBool A = true := ha
    simp only [matrix, ha', Bool.true_and, hd, decide_true]
    cases Encodable.decode (α := List Bool) b with
    | none => rfl
    | some w => exact (compare_sound A ha d w).2 (h w)
  · rintro ⟨d, hd⟩
    have hparts (b : ℕ) := hd b
    simp only [matrix, Bool.and_eq_true, decide_eq_true_eq] at hparts
    have ha : Admissible A := (hparts 0).1.1
    refine ⟨ha, d, (hparts 0).1.2, fun w => (compare_sound A ha d w).1 ?_⟩
    have hh := (hparts (Encodable.encode w)).2
    simpa only [Encodable.encodek] using hh

theorem isolation_sigma2 (r : ℕ) : IsSigma2 (fun A : Code r => Admissible A ∧ Isolated A) := by
  obtain ⟨R, hR, h⟩ := numerator_sigma2 r
  refine ⟨R, hR, fun A => ?_⟩
  change (Admissible A ∧ Isolated A) ↔ _
  rw [← SixRatHard.numeratorOne_iff_isolated]
  exact h A

theorem answer : frozenRat := ⟨isolation_sigma2 6, numerator_sigma2 6, SixRatHard.hardness⟩

end SixRatUpper

#print axioms SixRatUpper.compare_sound
#print axioms SixRatUpper.numerator_sigma2
#print axioms SixRatUpper.answer
