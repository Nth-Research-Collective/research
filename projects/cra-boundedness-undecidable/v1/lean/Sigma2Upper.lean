import Challenge
import Mathlib.Computability.Primrec.List

namespace Sigma2Upper

open Challenge (Expr Edge Row Code Value Valuation evalExpr step cost Bounded)

/-! ### Arithmetic primitives on `ℤ` and `Option ℤ` -/

private theorem primrec_toSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) := by
  have heq : (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) = fun z =>
      bif (Encodable.encode z).bodd then Sum.inr (Encodable.encode z).div2
      else Sum.inl (Encodable.encode z).div2 := by
    funext z
    cases z with
    | ofNat n =>
      change Sum.inl n = _
      have he : Encodable.encode (Int.ofNat n) = 2 * n := rfl
      rw [he]
      simp [Nat.bodd_mul, Nat.div2_val]
    | negSucc n =>
      change Sum.inr n = _
      have he : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
      rw [he]
      simp [Nat.bodd_succ, Nat.bodd_mul, Nat.div2_val]
  rw [heq]
  exact Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
    (Primrec.sumInr.comp (Primrec.nat_div2.comp Primrec.encode))
    (Primrec.sumInl.comp (Primrec.nat_div2.comp Primrec.encode))

private theorem primrec_ofSum : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) := by
  have heq : (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) =
      fun s => Denumerable.ofNat ℤ (Encodable.encode s) := by
    funext s
    cases s with
    | inl n =>
      change Int.ofNat n = Denumerable.ofNat ℤ (2 * n)
      have he : Encodable.encode (Int.ofNat n) = 2 * n := rfl
      rw [← he, Denumerable.ofNat_encode]
    | inr n =>
      change Int.negSucc n = Denumerable.ofNat ℤ (2 * n + 1)
      have he : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
      rw [← he, Denumerable.ofNat_encode]
  rw [heq]
  exact (Primrec.ofNat ℤ).comp Primrec.encode

private def intAddNatSum (x y : ℕ ⊕ ℕ) : ℕ ⊕ ℕ :=
  match x, y with
  | .inl a, .inl b => .inl (a + b)
  | .inr a, .inr b => .inr (a + b + 1)
  | .inl a, .inr b => if b < a then .inl (a - (b + 1)) else .inr (b - a)
  | .inr a, .inl b => if a < b then .inl (b - (a + 1)) else .inr (a - b)

private theorem intAddNatSum_eq (x y : ℤ) :
    Equiv.intEquivNatSumNat.symm
      (intAddNatSum (Equiv.intEquivNatSumNat x) (Equiv.intEquivNatSumNat y)) = x + y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => rfl
    | negSucc b =>
      dsimp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, intAddNatSum]
      split
      · change ((a - (b + 1) : ℕ) : ℤ) = (a : ℤ) + Int.negSucc b; omega
      · change Int.negSucc (b - a) = (a : ℤ) + Int.negSucc b; omega
  | negSucc a =>
    cases y with
    | ofNat b =>
      dsimp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, intAddNatSum]
      split
      · change ((b - (a + 1) : ℕ) : ℤ) = Int.negSucc a + (b : ℤ); omega
      · change Int.negSucc (a - b) = Int.negSucc a + (b : ℤ); omega
    | negSucc b =>
      dsimp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, intAddNatSum]
      change Int.negSucc (a + b + 1) = Int.negSucc a + Int.negSucc b
      omega

private theorem primrec_intAdd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hL : Primrec₂ fun (p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) (a : ℕ) =>
      Sum.casesOn (motive := fun _ => ℕ ⊕ ℕ) p.2 (fun b => Sum.inl (a + b))
        (fun b => if b < a then Sum.inl (a - (b + 1)) else Sum.inr (b - a)) := by
    refine Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact Primrec.sumInl.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    · exact Primrec.ite
        (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.sumInl.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))))
        (Primrec.sumInr.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  have hR : Primrec₂ fun (p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) (a : ℕ) =>
      Sum.casesOn (motive := fun _ => ℕ ⊕ ℕ) p.2
        (fun b => if a < b then Sum.inl (b - (a + 1)) else Sum.inr (a - b))
        (fun b => Sum.inr (a + b + 1)) := by
    refine Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact Primrec.ite
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.snd
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))))
        (Primrec.sumInr.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.sumInr.comp
        (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const 1))
  have hsum : Primrec₂ intAddNatSum :=
    (Primrec.sumCasesOn (Primrec.fst : Primrec fun p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ) => p.1) hL hR).of_eq
      fun p => by cases p.1 <;> cases p.2 <;> rfl
  exact (primrec_ofSum.comp (hsum.comp (primrec_toSum.comp Primrec.fst)
    (primrec_toSum.comp Primrec.snd))).of_eq fun p => intAddNatSum_eq p.1 p.2

private def intLtNatSum (x y : ℕ ⊕ ℕ) : Bool :=
  match x, y with
  | .inl a, .inl b => decide (a < b)
  | .inl _, .inr _ => false
  | .inr _, .inl _ => true
  | .inr a, .inr b => decide (b < a)

private theorem intLtNatSum_eq (x y : ℤ) :
    intLtNatSum (Equiv.intEquivNatSumNat x) (Equiv.intEquivNatSumNat y) = decide (x < y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      dsimp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, intLtNatSum]
      by_cases h : a < b <;> simp [h]
    | negSucc b =>
      dsimp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, intLtNatSum]
      have h : ¬ ((a : ℤ) < Int.negSucc b) := by omega
      simpa using (decide_eq_false h).symm
  | negSucc a =>
    cases y with
    | ofNat b =>
      dsimp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, intLtNatSum]
      have h : Int.negSucc a < (b : ℤ) := by omega
      simpa using (decide_eq_true h).symm
    | negSucc b =>
      dsimp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, intLtNatSum]
      by_cases h : b < a
      · have h' : Int.negSucc a < Int.negSucc b := by omega
        simp [h, h']
      · have h' : ¬ (Int.negSucc a < Int.negSucc b) := by omega
        simp [h, h']

private theorem primrec_intLt : Primrec₂ (fun x y : ℤ => decide (x < y)) := by
  have hL : Primrec₂ fun (p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) (a : ℕ) =>
      Sum.casesOn (motive := fun _ => Bool) p.2 (fun b => decide (a < b)) (fun _ => false) := by
    refine Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide
    · exact Primrec.const false
  have hR : Primrec₂ fun (p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) (a : ℕ) =>
      Sum.casesOn (motive := fun _ => Bool) p.2 (fun _ => true) (fun b => decide (b < a)) := by
    refine Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst) ?_ ?_
    · exact Primrec.const true
    · exact (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide
  have hsum : Primrec₂ intLtNatSum :=
    (Primrec.sumCasesOn (Primrec.fst : Primrec fun p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ) => p.1) hL hR).of_eq
      fun p => by cases p.1 <;> cases p.2 <;> rfl
  exact (hsum.comp (primrec_toSum.comp Primrec.fst)
    (primrec_toSum.comp Primrec.snd)).of_eq fun p => intLtNatSum_eq p.1 p.2

private def optAdd (x : Option ℤ) (c : ℤ) : Option ℤ :=
  match x with
  | none => none
  | some z => some (z + c)

private def optMin (x y : Option ℤ) : Option ℤ :=
  match x, y with
  | none, y => y
  | some a, none => some a
  | some a, some b => bif decide (a < b) then some a else some b

private def optLtNat (x : Option ℤ) (B : ℕ) : Bool :=
  match x with
  | none => false
  | some z => decide (z < (B : ℤ))

private theorem primrec_optAdd : Primrec₂ optAdd := by
  have h : Primrec₂ fun (p : Option ℤ × ℤ) (z : ℤ) => some (z + p.2) :=
    Primrec.option_some.comp (primrec_intAdd.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact (Primrec.option_casesOn (Primrec.fst : Primrec fun p : Option ℤ × ℤ => p.1)
    (Primrec.const none) h).of_eq fun p => by cases p.1 <;> rfl

private theorem primrec_optMin : Primrec₂ optMin := by
  have hinner : Primrec₂ fun (q : (Option ℤ × Option ℤ) × ℤ) (b : ℤ) =>
      bif decide (q.2 < b) then some q.2 else some b :=
    Primrec.cond
      (primrec_intLt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.option_some.comp Primrec.snd)
  have hsome : Primrec₂ fun (p : Option ℤ × Option ℤ) (a : ℤ) =>
      Option.casesOn (motive := fun _ => Option ℤ) p.2 (some a)
        (fun b => bif decide (a < b) then some a else some b) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) hinner
  exact (Primrec.option_casesOn (Primrec.fst : Primrec fun p : Option ℤ × Option ℤ => p.1)
    Primrec.snd hsome).of_eq fun p => by cases p.1 <;> cases p.2 <;> rfl

private theorem primrec_optLtNat : Primrec₂ optLtNat := by
  have hcast : Primrec fun n : ℕ => (n : ℤ) :=
    (primrec_ofSum.comp Primrec.sumInl).of_eq fun _ => rfl
  have hsome : Primrec₂ fun (p : Option ℤ × ℕ) (z : ℤ) => decide (z < (p.2 : ℤ)) :=
    primrec_intLt.comp Primrec.snd (hcast.comp (Primrec.snd.comp Primrec.fst))
  exact (Primrec.option_casesOn (Primrec.fst : Primrec fun p : Option ℤ × ℕ => p.1)
    (Primrec.const false) hsome).of_eq fun p => by cases p.1 <;> rfl

private def toVal : Option ℤ → Value
  | none => ⊤
  | some z => (z : Value)

private theorem toVal_optAdd (x : Option ℤ) (c : ℤ) :
    toVal (optAdd x c) = toVal x + (c : Value) := by
  cases x <;> rfl

private theorem toVal_optMin (x y : Option ℤ) :
    toVal (optMin x y) = min (toVal x) (toVal y) := by
  cases x with
  | none => simp [optMin, toVal]
  | some a =>
    cases y with
    | none => simp [optMin, toVal]
    | some b =>
      dsimp only [optMin, toVal]
      by_cases h : a < b
      · have hle : a ≤ b := le_of_lt h
        simp [h, min_eq_left (WithTop.coe_le_coe.mpr hle)]
      · have hle : b ≤ a := le_of_not_gt h
        simp [h, min_eq_right (WithTop.coe_le_coe.mpr hle)]

private theorem optLtNat_iff (x : Option ℤ) (B : ℕ) :
    optLtNat x B = true ↔ toVal x < ((B : ℤ) : Value) := by
  cases x with
  | none => simp [optLtNat, toVal]
  | some z => simp [optLtNat, toVal]

/-! ### Unrestricted-dimension CRA tables and exact evaluator -/

abbrev UExpr := Sum ℤ (List (ℕ × ℤ))
abbrev UEdge := ℕ × List UExpr
abbrev URow := UEdge × UEdge × UExpr
abbrev UCode := ℕ × List URow

def evalUExpr (v : List (Option ℤ)) : UExpr → Option ℤ
  | .inl c => some c
  | .inr ts => ts.foldl (fun acc p => optMin acc (optAdd (v[p.1]?.join) p.2)) none

def stepU (U : UCode) (cfg : ℕ × List (Option ℤ)) (b : Bool) : ℕ × List (Option ℤ) :=
  match U.2[cfg.1]? with
  | none => cfg
  | some row =>
    let e := bif b then row.2.1 else row.1
    (e.1, (List.range U.1).map fun i =>
      match e.2[i]? with
      | none => none
      | some expr => evalUExpr cfg.2 expr)

def costU (U : UCode) (w : List Bool) : Option ℤ :=
  let res := w.foldl (stepU U) (0, List.replicate U.1 (some 0))
  match U.2[res.1]? with
  | none => none
  | some row => evalUExpr res.2 row.2.2

def BoundedU (U : UCode) : Prop :=
  ∃ B : ℕ, ∀ w : List Bool, toVal (costU U w) < ((B : ℤ) : Value)

def embedExpr {r : ℕ} : Expr r → UExpr
  | .inl c => .inl c
  | .inr ts => .inr (ts.map fun p => (p.1.val, p.2))

def embedEdge {r : ℕ} (e : Edge r) : UEdge :=
  (e.1, e.2.map embedExpr)

def embedRow {r : ℕ} (row : Row r) : URow :=
  (embedEdge row.1, embedEdge row.2.1, embedExpr row.2.2)

def embedCode {r : ℕ} (A : Code r) : UCode :=
  (r, A.map embedRow)

private theorem evalUExpr_embed {r : ℕ} (v : List (Option ℤ)) (val : Valuation r)
    (heq : ∀ i : Fin r, toVal (v[i.val]?.join) = val i) (e : Expr r) :
    toVal (evalUExpr v (embedExpr e)) = evalExpr val e := by
  cases e with
  | inl c => rfl
  | inr ts =>
    dsimp only [embedExpr, evalUExpr, evalExpr]
    rw [List.foldl_map]
    suffices ∀ init : Option ℤ,
        toVal (ts.foldl (fun acc p => optMin acc (optAdd (v[p.1.val]?.join) p.2)) init) =
          ts.foldl (fun acc p => min acc (val p.1 + (p.2 : Value))) (toVal init) by
      exact this none
    induction ts with
    | nil => intro init; rfl
    | cons p ts ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, toVal_optMin, toVal_optAdd, heq p.1]

private theorem stepU_embed {r : ℕ} (A : Code r) (q : ℕ) (v : List (Option ℤ))
    (val : Valuation r) (hv : v.length = r)
    (heq : ∀ i : Fin r, toVal (v[i.val]?.join) = val i) (b : Bool) :
    let resU := stepU (embedCode A) (q, v) b
    let resC := step A (q, val) b
    resU.1 = resC.1 ∧ resU.2.length = r ∧
      ∀ i : Fin r, toVal (resU.2[i.val]?.join) = resC.2 i := by
  dsimp only [stepU, step, embedCode]
  rw [List.getElem?_map]
  cases hrow : A[q]? with
  | none =>
    exact ⟨rfl, hv, heq⟩
  | some row =>
    dsimp only [Option.map_some, embedRow, embedEdge]
    cases b <;> dsimp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨rfl, by simp, fun i => ?_⟩
      rw [List.getElem?_map, List.getElem?_range i.isLt]
      dsimp only [Option.map_some, Option.join]
      rw [List.getElem?_map]
      cases he : row.1.2[i.val]? with
      | none => simp [he, toVal]
      | some expr => simpa [he] using evalUExpr_embed v val heq expr
    · refine ⟨rfl, by simp, fun i => ?_⟩
      rw [List.getElem?_map, List.getElem?_range i.isLt]
      dsimp only [Option.map_some, Option.join]
      rw [List.getElem?_map]
      cases he : row.2.1.2[i.val]? with
      | none => simp [he, toVal]
      | some expr => simpa [he] using evalUExpr_embed v val heq expr

theorem costU_embed {r : ℕ} (A : Code r) (w : List Bool) :
    toVal (costU (embedCode A) w) = cost A w := by
  have hfold : ∀ (w : List Bool) (q : ℕ) (v : List (Option ℤ)) (val : Valuation r),
      v.length = r → (∀ i : Fin r, toVal (v[i.val]?.join) = val i) →
      let resU := w.foldl (stepU (embedCode A)) (q, v)
      let resC := w.foldl (step A) (q, val)
      resU.1 = resC.1 ∧ resU.2.length = r ∧
        ∀ i : Fin r, toVal (resU.2[i.val]?.join) = resC.2 i := by
    intro w
    induction w with
    | nil => intro q v val hv heq; exact ⟨rfl, hv, heq⟩
    | cons b w ih =>
      intro q v val hv heq
      obtain ⟨h1, hlen, h2⟩ := stepU_embed A q v val hv heq b
      simp only [List.foldl_cons]
      have hres := ih (stepU (embedCode A) (q, v) b).1 (stepU (embedCode A) (q, v) b).2
        (step A (q, val) b).2 hlen h2
      have hpU : ((stepU (embedCode A) (q, v) b).1, (stepU (embedCode A) (q, v) b).2) =
          stepU (embedCode A) (q, v) b := rfl
      have hpC : ((step A (q, val) b).1, (step A (q, val) b).2) = step A (q, val) b := rfl
      rw [hpU] at hres
      simpa [h1, hpC] using hres
  have hinitLen : (List.replicate r (some (0 : ℤ))).length = r := List.length_replicate
  have hinitEq : ∀ i : Fin r, toVal ((List.replicate r (some (0 : ℤ)))[i.val]?.join) = (0 : Value) := by
    intro i
    simp [i.isLt, toVal]
  obtain ⟨hq, hlen, hval⟩ := hfold w 0 (List.replicate r (some 0)) (fun _ => 0) hinitLen hinitEq
  unfold costU cost
  change toVal (match (embedCode A).2[(w.foldl (stepU (embedCode A)) (0, List.replicate r (some 0))).1]? with
    | none => none
    | some row => evalUExpr (w.foldl (stepU (embedCode A)) (0, List.replicate r (some 0))).2 row.2.2) = _
  rw [hq]
  dsimp only [embedCode]
  rw [List.getElem?_map]
  cases hrow : A[(w.foldl (step A) (0, fun _ => 0)).1]? with
  | none => rfl
  | some row =>
    dsimp only [Option.map_some, embedRow, Option.elim]
    exact evalUExpr_embed _ _ hval row.2.2

theorem boundedU_embed_iff {r : ℕ} (A : Code r) :
    BoundedU (embedCode A) ↔ Bounded A := by
  unfold BoundedU Bounded
  simp [costU_embed]

/-! ### Primrec proof for `costU` and `Σ⁰₂` upper bounds -/

private theorem primrec_optJoin {α} [Primcodable α] :
    Primrec (Option.join : Option (Option α) → Option α) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const none) Primrec₂.right).of_eq fun o => by
    cases o <;> rfl

private theorem primrec_evalUExpr : Primrec₂ evalUExpr := by
  have hstep : Primrec₂ fun (q : (List (Option ℤ) × UExpr) × List (ℕ × ℤ))
      (s : Option ℤ × (ℕ × ℤ)) =>
      optMin s.1 (optAdd (q.1.1[s.2.1]?.join) s.2.2) := by
    have hv : Primrec fun x : ((List (Option ℤ) × UExpr) × List (ℕ × ℤ)) × (Option ℤ × (ℕ × ℤ)) =>
        x.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hacc : Primrec fun x : ((List (Option ℤ) × UExpr) × List (ℕ × ℤ)) × (Option ℤ × (ℕ × ℤ)) =>
        x.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hi : Primrec fun x : ((List (Option ℤ) × UExpr) × List (ℕ × ℤ)) × (Option ℤ × (ℕ × ℤ)) =>
        x.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hc : Primrec fun x : ((List (Option ℤ) × UExpr) × List (ℕ × ℤ)) × (Option ℤ × (ℕ × ℤ)) =>
        x.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact primrec_optMin.comp hacc
      (primrec_optAdd.comp (primrec_optJoin.comp (Primrec.list_getElem?.comp hv hi)) hc)
  have hL : Primrec₂ fun (_ : List (Option ℤ) × UExpr) (c : ℤ) => some c :=
    Primrec.option_some.comp Primrec.snd
  have hR : Primrec₂ fun (p : List (Option ℤ) × UExpr) (ts : List (ℕ × ℤ)) =>
      ts.foldl (fun acc t => optMin acc (optAdd (p.1[t.1]?.join) t.2)) none :=
    Primrec.list_foldl Primrec.snd (Primrec.const none) hstep
  exact (Primrec.sumCasesOn (Primrec.snd : Primrec fun p : List (Option ℤ) × UExpr => p.2)
    hL hR).of_eq fun p => by cases p.2 <;> rfl

private def evalEdgeEntry (v : List (Option ℤ)) (e : UEdge) (i : ℕ) : Option ℤ :=
  Option.casesOn (e.2[i]?) none (evalUExpr v)

private theorem primrec_evalEdgeEntry :
    Primrec fun p : (List (Option ℤ) × UEdge) × ℕ => evalEdgeEntry p.1.1 p.1.2 p.2 := by
  unfold evalEdgeEntry
  exact Primrec.option_casesOn
    (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
    (Primrec.const none)
    (primrec_evalUExpr.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

private theorem primrec_stepU : Primrec fun p : UCode × (ℕ × List (Option ℤ)) × Bool =>
    stepU p.1 p.2.1 p.2.2 := by
  have hrow : Primrec fun p : UCode × (ℕ × List (Option ℤ)) × Bool => p.1.2[p.2.1.1]? :=
    Primrec.list_getElem?.comp
      (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have he : Primrec fun q : (UCode × (ℕ × List (Option ℤ)) × Bool) × URow =>
      bif q.1.2.2 then q.2.2.1 else q.2.1 :=
    Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  have hr : Primrec fun q : (UCode × (ℕ × List (Option ℤ)) × Bool) × URow => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hval : Primrec fun q : (UCode × (ℕ × List (Option ℤ)) × Bool) × URow => q.1.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hevalEntry : Primrec₂ fun (q : (UCode × (ℕ × List (Option ℤ)) × Bool) × URow) (i : ℕ) =>
      evalEdgeEntry q.1.2.1.2 (bif q.1.2.2 then q.2.2.1 else q.2.1) i :=
    primrec_evalEdgeEntry.comp
      (Primrec.pair (Primrec.pair (hval.comp Primrec.fst) (he.comp Primrec.fst)) Primrec.snd)
  have hsome : Primrec₂ fun (p : UCode × (ℕ × List (Option ℤ)) × Bool) (row : URow) =>
      ((bif p.2.2 then row.2.1 else row.1).1,
        (List.range p.1.1).map (evalEdgeEntry p.2.1.2 (bif p.2.2 then row.2.1 else row.1))) :=
    Primrec.pair (Primrec.fst.comp he) (Primrec.list_map (Primrec.list_range.comp hr) hevalEntry)
  exact (Primrec.option_casesOn hrow (Primrec.fst.comp Primrec.snd) hsome).of_eq fun p => by
    unfold stepU
    cases p.1.2[p.2.1.1]? with
    | none => rfl
    | some row =>
      dsimp only
      congr 1
      refine List.map_congr_left fun i _ => ?_
      unfold evalEdgeEntry
      cases (bif p.2.2 then row.2.1 else row.1).2[i]? <;> rfl

private theorem primrec_list_replicate {α} [Primcodable α] (a : α) :
    Primrec fun n : ℕ => List.replicate n a :=
  (Primrec.list_map Primrec.list_range (Primrec.const a).to₂).of_eq fun n => by
    simp

theorem primrec_costU : Primrec₂ costU := by
  have hinit : Primrec fun p : UCode × List Bool =>
      (0, List.replicate p.1.1 (some (0 : ℤ))) :=
    Primrec.pair (Primrec.const 0)
      ((primrec_list_replicate (some (0 : ℤ))).comp (Primrec.fst.comp Primrec.fst))
  have hfoldStep : Primrec₂ fun (p : UCode × List Bool) (s : (ℕ × List (Option ℤ)) × Bool) =>
      stepU p.1 s.1 s.2 :=
    primrec_stepU.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hres : Primrec fun p : UCode × List Bool =>
      p.2.foldl (stepU p.1) (0, List.replicate p.1.1 (some 0)) :=
    Primrec.list_foldl Primrec.snd hinit hfoldStep
  have hrow : Primrec fun p : UCode × List Bool =>
      p.1.2[(p.2.foldl (stepU p.1) (0, List.replicate p.1.1 (some 0))).1]? :=
    Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp hres)
  have hsome : Primrec₂ fun (p : UCode × List Bool) (row : URow) =>
      evalUExpr (p.2.foldl (stepU p.1) (0, List.replicate p.1.1 (some 0))).2 row.2.2 :=
    primrec_evalUExpr.comp (Primrec.snd.comp (hres.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.option_casesOn hrow (Primrec.const none) hsome).of_eq fun p => by
    unfold costU
    dsimp only
    cases p.1.2[(p.2.foldl (stepU p.1) (0, List.replicate p.1.1 (some 0))).1]? <;> rfl

/-- Unrestricted-dimension CRA upper boundedness is in `Σ⁰₂`. -/
theorem boundedU_sigma2 :
    ∃ R : UCode × ℕ × ℕ → Bool,
      Computable R ∧
      ∀ U : UCode, BoundedU U ↔ ∃ B : ℕ, ∀ n : ℕ, R (U, B, n) = true := by
  let R : UCode × ℕ × ℕ → Bool := fun p =>
    Option.casesOn (Encodable.decode (α := List Bool) p.2.2) true
      (fun w => optLtNat (costU p.1 w) p.2.1)
  have hR : Primrec R :=
    Primrec.option_casesOn
      (Primrec.decode.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const true)
      (primrec_optLtNat.comp
        (primrec_costU.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  refine ⟨R, hR.to_comp, fun U => ?_⟩
  unfold BoundedU
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun n => ?_⟩
    dsimp only [R]
    cases hw : Encodable.decode (α := List Bool) n with
    | none => rfl
    | some w => exact (optLtNat_iff _ B).mpr (hB w)
  · rintro ⟨B, hB⟩
    refine ⟨B, fun w => ?_⟩
    have h := hB (Encodable.encode w)
    dsimp only [R] at h
    rw [Encodable.encodek] at h
    exact (optLtNat_iff _ B).mp h

private theorem primrec_embedCode (r : ℕ) : Primrec (@embedCode r) := by
  have hfinVal : Primrec (fun i : Fin r => i.val) :=
    Primrec.encode.of_eq fun _ => rfl
  have hL : Primrec₂ fun (_ : Expr r) (c : ℤ) => (Sum.inl c : UExpr) :=
    Primrec.sumInl.comp Primrec.snd
  have hPair : Primrec₂ fun (_ : Expr r × List (Fin r × ℤ)) (t : Fin r × ℤ) =>
      (t.1.val, t.2) :=
    Primrec.pair (hfinVal.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have hR : Primrec₂ fun (_ : Expr r) (ts : List (Fin r × ℤ)) =>
      (Sum.inr (ts.map fun t => (t.1.val, t.2)) : UExpr) :=
    Primrec.sumInr.comp (Primrec.list_map Primrec.snd hPair)
  have hembedExpr : Primrec (@embedExpr r) :=
    (Primrec.sumCasesOn Primrec.id hL hR).of_eq fun e => by cases e <;> rfl
  have hembedEdge : Primrec (@embedEdge r) :=
    Primrec.pair Primrec.fst (Primrec.list_map Primrec.snd (hembedExpr.comp Primrec.snd))
  have hembedRow : Primrec (@embedRow r) :=
    Primrec.pair (hembedEdge.comp Primrec.fst)
      (Primrec.pair (hembedEdge.comp (Primrec.fst.comp Primrec.snd))
        (hembedExpr.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.pair (Primrec.const r) (Primrec.list_map Primrec.id (hembedRow.comp Primrec.snd))

/-- For every fixed register count `r`, `Challenge.Bounded` is in `Σ⁰₂`. -/
theorem bounded_sigma2 (r : ℕ) :
    ∃ R : Code r × ℕ × ℕ → Bool,
      Computable R ∧
      ∀ A : Code r, Bounded A ↔ ∃ B : ℕ, ∀ n : ℕ, R (A, B, n) = true := by
  obtain ⟨R, hR, hspec⟩ := boundedU_sigma2
  refine ⟨fun p => R (embedCode p.1, p.2), ?_, fun A => ?_⟩
  · exact hR.comp (((primrec_embedCode r).to_comp.comp Computable.fst).pair Computable.snd)
  · rw [← boundedU_embed_iff A, hspec (embedCode A)]

end Sigma2Upper

#print axioms Sigma2Upper.costU_embed
#print axioms Sigma2Upper.boundedU_sigma2
#print axioms Sigma2Upper.bounded_sigma2
