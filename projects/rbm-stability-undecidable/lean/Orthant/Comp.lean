import Orthant.Data
import Orthant.UniEnd
import Mathlib.Computability.Primrec.List

/-! # The entries of the reflection matrix are primitive recursive functions of the Turing machine -/

namespace Orthant
open Primrec

/-- `f` is a rational function of the machine, and codes of its values are primitive recursive. -/
def CQ (f : TM → ℝ) : Prop := ∃ g : TM → QCode, Primrec g ∧ ∀ T, ((g T).val : ℝ) = f T

/-! ## Arithmetic with codes -/

namespace QCode
def add (x y : QCode) : QCode :=
  (x.1 * (y.2.2 + 1) + y.1 * (x.2.2 + 1), x.2.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1), x.2.2 * y.2.2 + x.2.2 + y.2.2)
def mul (x y : QCode) : QCode :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, x.2.2 * y.2.2 + x.2.2 + y.2.2)
def neg (x : QCode) : QCode := (x.2.1, x.1, x.2.2)
def inv (x : QCode) : QCode :=
  if x.2.1 < x.1 then (x.2.2 + 1, 0, x.1 - x.2.1 - 1) else if x.1 < x.2.1 then (0, x.2.2 + 1, x.2.1 - x.1 - 1) else (0, 0, 0)
def abs (x : QCode) : QCode := if x.2.1 ≤ x.1 then x else x.neg

theorem val_eq (x : QCode) : (x.val : ℝ) = ((x.1 : ℝ) - x.2.1) / (x.2.2 + 1) := by unfold val; push_cast; rfl
theorem val_add (x y : QCode) : ((x.add y).val : ℝ) = x.val + y.val := by
  rw [val_eq, val_eq, val_eq]; unfold add; push_cast
  rw [div_add_div _ _ (by positivity) (by positivity)]; congr 1 <;> ring
theorem val_mul (x y : QCode) : ((x.mul y).val : ℝ) = x.val * y.val := by
  rw [val_eq, val_eq, val_eq]; unfold mul; push_cast
  rw [div_mul_div_comm]; congr 1 <;> ring
theorem val_neg (x : QCode) : ((x.neg).val : ℝ) = -x.val := by
  rw [val_eq, val_eq]; unfold neg; ring
theorem val_inv (x : QCode) : ((x.inv).val : ℝ) = (x.val : ℝ)⁻¹ := by
  rw [val_eq x, val_eq, inv_div]; unfold inv
  split_ifs with h1 h2
  · have : ((x.1 - x.2.1 - 1 : ℕ) : ℝ) = x.1 - x.2.1 - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub h1.le]; simp
    simp only [this]; push_cast; congr 1 <;> ring
  · have : ((x.2.1 - x.1 - 1 : ℕ) : ℝ) = x.2.1 - x.1 - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub h2.le]; simp
    simp only [this]; push_cast
    rw [show (x.1 : ℝ) - x.2.1 = -(x.2.1 - x.1 - 1 + 1) by ring, div_neg]; ring
  · have : x.1 = x.2.1 := by omega
    rw [this]; simp
theorem val_abs (x : QCode) : ((x.abs).val : ℝ) = |(x.val : ℝ)| := by
  have p : (0 : ℝ) < x.2.2 + 1 := by positivity
  unfold abs; split_ifs with h
  · have : (x.2.1 : ℝ) ≤ x.1 := by exact_mod_cast h
    rw [abs_of_nonneg]; rw [val_eq]; exact div_nonneg (by linarith) p.le
  · have : (x.1 : ℝ) ≤ x.2.1 := by exact_mod_cast (not_le.1 h).le
    rw [val_neg, abs_of_nonpos]; rw [val_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) p.le

theorem p_add : Primrec₂ add := by
  have a := (fst : Primrec (Prod.fst : QCode × QCode → QCode)); have b := (snd : Primrec (Prod.snd : QCode × QCode → QCode))
  have a1 := fst.comp a; have a2 := fst.comp (snd.comp a); have a3 := snd.comp (snd.comp a)
  have b1 := fst.comp b; have b2 := fst.comp (snd.comp b); have b3 := snd.comp (snd.comp b)
  exact (nat_add.comp (nat_mul.comp a1 (succ.comp b3)) (nat_mul.comp b1 (succ.comp a3))).pair
    ((nat_add.comp (nat_mul.comp a2 (succ.comp b3)) (nat_mul.comp b2 (succ.comp a3))).pair
      (nat_add.comp (nat_add.comp (nat_mul.comp a3 b3) a3) b3))
theorem p_mul : Primrec₂ mul := by
  have a := (fst : Primrec (Prod.fst : QCode × QCode → QCode)); have b := (snd : Primrec (Prod.snd : QCode × QCode → QCode))
  have a1 := fst.comp a; have a2 := fst.comp (snd.comp a); have a3 := snd.comp (snd.comp a)
  have b1 := fst.comp b; have b2 := fst.comp (snd.comp b); have b3 := snd.comp (snd.comp b)
  exact (nat_add.comp (nat_mul.comp a1 b1) (nat_mul.comp a2 b2)).pair
    ((nat_add.comp (nat_mul.comp a1 b2) (nat_mul.comp a2 b1)).pair
      (nat_add.comp (nat_add.comp (nat_mul.comp a3 b3) a3) b3))
theorem p_neg : Primrec neg := (fst.comp snd).pair (fst.pair (snd.comp snd))
theorem p_inv : Primrec inv := by
  have a1 := (fst : Primrec (Prod.fst : QCode → ℕ)); have a2 := (fst.comp snd : Primrec fun x : QCode => x.2.1)
  have a3 := (snd.comp snd : Primrec fun x : QCode => x.2.2)
  exact Primrec.ite (nat_lt.comp a2 a1) ((succ.comp a3).pair ((const 0).pair (nat_sub.comp (nat_sub.comp a1 a2) (const 1))))
    (Primrec.ite (nat_lt.comp a1 a2) ((const 0).pair ((succ.comp a3).pair (nat_sub.comp (nat_sub.comp a2 a1) (const 1)))) (const _))
theorem p_abs : Primrec abs := Primrec.ite (nat_le.comp (fst.comp snd) fst) .id p_neg
end QCode

namespace CQ
variable {f g : TM → ℝ}
theorem natFn {k : TM → ℕ} (hk : Primrec k) : CQ fun T => (k T : ℝ) :=
  ⟨fun T => (k T, 0, 0), hk.pair (const _), fun T => by simp [QCode.val]⟩
theorem nat (n : ℕ) : CQ fun _ => (n : ℝ) := natFn (Primrec.const n)
theorem zero : CQ fun _ => (0 : ℝ) := by simpa using nat 0
theorem one : CQ fun _ => (1 : ℝ) := by simpa using nat 1
theorem ofNat (n : ℕ) [n.AtLeastTwo] : CQ fun _ => (OfNat.ofNat n : ℝ) := nat n
theorem add (hf : CQ f) (hg : CQ g) : CQ fun T => f T + g T := by
  obtain ⟨a, a1, a2⟩ := hf; obtain ⟨b, b1, b2⟩ := hg
  exact ⟨fun T => (a T).add (b T), QCode.p_add.comp a1 b1, fun T => by rw [QCode.val_add, a2, b2]⟩
theorem mul (hf : CQ f) (hg : CQ g) : CQ fun T => f T * g T := by
  obtain ⟨a, a1, a2⟩ := hf; obtain ⟨b, b1, b2⟩ := hg
  exact ⟨fun T => (a T).mul (b T), QCode.p_mul.comp a1 b1, fun T => by rw [QCode.val_mul, a2, b2]⟩
theorem neg (hf : CQ f) : CQ fun T => -f T := by
  obtain ⟨a, a1, a2⟩ := hf
  exact ⟨fun T => (a T).neg, QCode.p_neg.comp a1, fun T => by rw [QCode.val_neg, a2]⟩
theorem inv (hf : CQ f) : CQ fun T => (f T)⁻¹ := by
  obtain ⟨a, a1, a2⟩ := hf
  exact ⟨fun T => (a T).inv, QCode.p_inv.comp a1, fun T => by rw [QCode.val_inv, a2]⟩
theorem abs (hf : CQ f) : CQ fun T => |f T| := by
  obtain ⟨a, a1, a2⟩ := hf
  exact ⟨fun T => (a T).abs, QCode.p_abs.comp a1, fun T => by rw [QCode.val_abs, a2]⟩
theorem sub (hf : CQ f) (hg : CQ g) : CQ fun T => f T - g T := by simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem div (hf : CQ f) (hg : CQ g) : CQ fun T => f T / g T := by simpa only [div_eq_mul_inv] using hf.mul hg.inv
theorem max (hf : CQ f) (hg : CQ g) : CQ fun T => Max.max (f T) (g T) := by
  have : (fun T => Max.max (f T) (g T)) = fun T => (f T + g T + |f T - g T|) / 2 := by
    funext T
    rcases le_total (f T) (g T) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  rw [this]; exact ((hf.add hg).add (hf.sub hg).abs).div (ofNat 2)
theorem ite (p : Prop) [Decidable p] (hf : CQ f) (hg : CQ g) : CQ fun T => if p then f T else g T := by
  split_ifs <;> assumption
theorem sum {ι : Type} (s : Finset ι) {F : ι → TM → ℝ} (h : ∀ i, CQ (F i)) : CQ fun T => ∑ i ∈ s, F i T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih
theorem pow (n : ℕ) (hf : CQ f) : CQ fun T => f T ^ n := by
  induction n with
  | zero => simpa using one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
end CQ

theorem CQ.bt (t : Bool) : CQ fun _ => (Orthant.bt t : ℝ) := by unfold Orthant.bt; split_ifs; exacts [one, zero]

/-- Close goals of the form `CQ (fun T => expression)`. -/
macro "cq" : tactic => `(tactic| repeat' first
  | assumption | exact CQ.bt _ | exact CQ.zero | exact CQ.one | exact CQ.ofNat _ | exact CQ.nat _
  | apply CQ.add | apply CQ.sub | apply CQ.mul | apply CQ.div | apply CQ.inv | apply CQ.neg | apply CQ.abs | apply CQ.max | apply CQ.pow
  | apply CQ.ite | (apply CQ.sum; intro _))

/-! ## The table -/

theorem p_rep (b : Bool) : Primrec fun n : ℕ => List.replicate n b :=
  (list_map list_range (const b).to₂).of_eq fun n => by simp

theorem p_enc : Primrec fun x : (ℕ × ℕ) × Option (ℕ × ℕ × Fin 3) => enc x.1.1 x.1.2 x.2 := by
  have s := (fst.comp fst : Primrec fun x : (ℕ × ℕ) × Option (ℕ × ℕ × Fin 3) => x.1.1)
  have q := (snd.comp fst : Primrec fun x : (ℕ × ℕ) × Option (ℕ × ℕ × Fin 3) => x.1.2)
  have h1 := list_append.comp ((p_rep true).comp (succ.comp s)) ((p_rep false).comp (succ.comp q))
  let A := ((ℕ × ℕ) × Option (ℕ × ℕ × Fin 3)) × (ℕ × ℕ × Fin 3)
  have s' := (s.comp fst : Primrec fun y : A => y.1.1.1)
  have q' := (q.comp fst : Primrec fun y : A => y.1.1.2)
  have p := (fst.comp snd : Primrec fun y : A => y.2.1)
  have a := (fst.comp (snd.comp snd) : Primrec fun y : A => y.2.2.1)
  have μ := (snd.comp (snd.comp snd) : Primrec fun y : A => y.2.2.2)
  have b1 := (dom_finite fun μ : Fin 3 => decide (μ ≠ 0)).comp μ
  have b2 := (dom_finite fun μ : Fin 3 => decide (μ = 2)).comp μ
  have pad := (p_rep false).comp (nat_sub.comp (nat_sub.comp (nat_sub.comp (nat_add.comp s' q') (const 2)) a) p)
  have h2 := list_cons.comp b1 (list_append.comp ((p_rep true).comp a) (list_cons.comp (const false)
    (list_append.comp ((p_rep true).comp p) (list_cons.comp (const false) (list_cons.comp b2 pad)))))
  exact (option_casesOn snd h1 h2.to₂).of_eq fun ⟨⟨s, q⟩, o⟩ => by cases o <;> rfl

theorem p_tab : Primrec TM.tab := by
  have st := (fst : Primrec TM.st); have sy := (fst.comp snd : Primrec TM.sy)
  have ent : Primrec₂ TM.ent := by
    have h := list_getElem?.comp ((snd.comp snd).comp fst : Primrec fun x : TM × ℕ => x.1.2.2) snd
    exact (option_bind h (snd : Primrec fun y : (TM × ℕ) × Option (ℕ × ℕ × Fin 3) => y.2).to₂).of_eq fun x => by
      unfold TM.ent; cases x.1.2.2[x.2]? <;> rfl
  exact list_flatMap (list_range.comp (nat_mul.comp st sy))
    (p_enc.comp (((sy.comp fst).pair (st.comp fst)).pair ent)).to₂

theorem CQ.wd : CQ fun T => Orthant.wd T.tab 0 := by
  let h : Bool × QCode → QCode := fun x => QCode.mul (1, 0, 1) (QCode.add (if x.1 then (5, 0, 3) else (1, 0, 3)) (QCode.mul (1, 0, 1) x.2))
  have ph : Primrec h := QCode.p_mul.comp (const _) (QCode.p_add.comp ((dom_bool fun b => if b then (5, 0, 3) else (1, 0, 3)).comp fst)
    (QCode.p_mul.comp (const _) snd))
  refine ⟨fun T => T.tab.foldr (fun b s => h (b, s)) (0, 0, 0), list_foldr p_tab (const _) (ph.comp snd).to₂, fun T => ?_⟩
  beta_reduce; generalize T.tab = l
  induction l with
  | nil => simp [Orthant.wd, QCode.val]
  | cons b l ih =>
    simp only [List.foldr_cons, Orthant.wd, h]
    rw [QCode.val_mul, QCode.val_add, QCode.val_mul, ih]
    cases b <;> simp [QCode.val, Orthant.bt] <;> ring

theorem CQ.qpow : CQ fun T => (1 / 4 : ℝ) ^ T.tab.length := by
  let h : Bool × QCode → QCode := fun x => QCode.mul (1, 0, 3) x.2
  have ph : Primrec h := QCode.p_mul.comp (const _) snd
  refine ⟨fun T => T.tab.foldr (fun b s => h (b, s)) (1, 0, 0), list_foldr p_tab (const _) (ph.comp snd).to₂, fun T => ?_⟩
  beta_reduce; generalize T.tab = l
  induction l with
  | nil => simp [QCode.val]
  | cons b l ih =>
    simp only [List.foldr_cons, h, List.length_cons, pow_succ]
    rw [QCode.val_mul, ih]; simp [QCode.val]; ring

/-! ## The machine, the circuit, the network -/

section entries
theorem CQ.s : CQ fun T => (T.sy : ℝ) := CQ.natFn (fst.comp snd)
theorem CQ.q : CQ fun T => (T.st : ℝ) := CQ.natFn fst
theorem CQ.k : CQ fun T => (kp T.sy T.st : ℝ) :=
  CQ.natFn (nat_add.comp (nat_add.comp (fst.comp snd) fst) (const 2))
theorem CQ.i : CQ fun T => (io T.sy T.st : ℝ) := by
  unfold io; have := CQ.s; have := CQ.q; have := CQ.k; cq
theorem CQ.b : CQ fun T => (bs T.sy : ℝ) := by unfold bs; have := CQ.s; cq

/-- The affine machine of `T`. -/
noncomputable def TM.am (T : TM) : AM ℝ USt UBr URg := uni T.sy T.st T.tab
/-- `Λ = 2𝖻` and `A = 16 Λ⁴`. -/
noncomputable def TM.A (T : TM) : ℝ := 16 * (2 * bs T.sy) ^ 4
noncomputable def TM.th (T : TM) : ℝ := thU T.sy T.st
/-- The network of `T`. -/
noncomputable def TM.net (T : TM) : Net ℝ (Gate USt UBr URg) := T.am.net T.A T.th

theorem CQ.lo (β : UBr) (i : URg) : CQ fun T => T.am.lo β i := by
  have := CQ.s; have := CQ.q; have := CQ.k; have := CQ.i; have := CQ.b
  cases β <;> cases i <;> simp only [TM.am, uni, box] <;> (try split_ifs) <;>
    cq
theorem CQ.hi (β : UBr) (i : URg) : CQ fun T => T.am.hi β i := by
  have := CQ.s; have := CQ.q; have := CQ.k; have := CQ.i; have := CQ.b
  cases β <;> cases i <;> simp only [TM.am, uni, box] <;> (try split_ifs) <;>
    cq
theorem CQ.a (β : UBr) (i : URg) : CQ fun T => T.am.a β i := by
  have := CQ.i; have := CQ.b; have := CQ.qpow
  cases β <;> cases i <;> simp only [TM.am, uni, upd] <;> (try split_ifs) <;> cq
theorem CQ.c (β : UBr) (i : URg) : CQ fun T => T.am.c β i := by
  have := CQ.s; have := CQ.k; have := CQ.i; have := CQ.b; have := CQ.wd
  cases β <;> cases i <;> simp only [TM.am, uni, upd] <;> (try split_ifs) <;>
    cq
theorem CQ.A : CQ fun T => T.A := by unfold TM.A; have := CQ.b; cq
theorem CQ.th : CQ fun T => T.th := by unfold TM.th thU; have := CQ.i; cq
theorem CQ.g : CQ fun T => T.am.g := by
  unfold AM.g; refine CQ.one.add (CQ.sum _ fun β => CQ.sum _ fun i => (CQ.a β i).add (CQ.c β i).abs)
theorem CQ.chi : CQ fun T => T.am.chi T.A T.th := by unfold AM.chi; have := CQ.A; have := CQ.th; have := CQ.g; cq
theorem CQ.mu : CQ fun T => T.am.mu T.A := by unfold AM.mu AM.GG; have := CQ.A; have := CQ.g; cq
theorem CQ.cc (x : En URg) : CQ fun T => T.am.cc T.A T.th x := by
  have := CQ.A; have := CQ.th; have := CQ.g; have := CQ.mu
  cases x <;> simp only [AM.cc] <;> cq

theorem CQ.bb (j : Gate USt UBr URg) : CQ fun T => T.net.b j := by
  have := CQ.A; have := CQ.th; have := CQ.mu
  change CQ fun T => T.am.bb T.A T.th j
  cases j with
  | mem σ x => exact CQ.cc x
  | ob σ x => exact CQ.cc x
  | loR β i => have := CQ.lo β i; simp only [AM.bb]; cq
  | o β x =>
    cases x with
    | r i => have := CQ.a β i; have := CQ.c β i; simp only [AM.bb]; cq
    | _ => simp only [AM.bb]; cq
  | _ => simp only [AM.bb]; cq

theorem CQ.single {κ : Type} [DecidableEq κ] (i j : κ) : CQ fun _ => (Pi.single i (1 : ℝ) : κ → ℝ) j := by
  simp only [Pi.single_apply]; cq

theorem am_src (T : TM) (β : UBr) : T.am.src β = β.src := rfl
theorem am_tgt (T : TM) (β : UBr) : T.am.tgt β = β.tgt := rfl

theorem CQ.ww (j i : Gate USt UBr URg) : CQ fun T => T.net.w j i := by
  have := CQ.A; have := CQ.th; have := CQ.mu; have := CQ.chi
  have S := CQ.single i
  change CQ fun T => T.am.W T.A T.th (Pi.single i 1) j
  have ups : ∀ β, CQ fun T => T.am.ups (Pi.single i 1) β := fun β => by
    simp only [AM.ups, am_src]
    exact (((S _).add (S _)).add (S _)).add (CQ.sum _ fun i => (S _).add (S _))
  cases j with
  | p β => exact ups β
  | p' β => exact ups β
  | loR β k => simp only [AM.W, am_src]; exact ((CQ.lo β k).mul (S _)).add (S _)
  | hiR β k => simp only [AM.W, am_src]; exact (S _).add ((CQ.hi β k).mul (S _))
  | o β x =>
    cases x with
    | l => simp only [AM.W, am_src]; exact (CQ.A.mul (S _)).add (CQ.chi.mul (S _))
    | r k =>
      simp only [AM.W, am_src]
      exact (CQ.A.mul ((((CQ.a β k).mul (S _)).add (((CQ.c β k).max CQ.zero).mul (S _))).add
        (((CQ.c β k).neg.max CQ.zero).mul (S _)))).add (CQ.chi.mul (S _))
    | e => simp only [AM.W]; exact (CQ.mu.mul (S _)).add (((CQ.ofNat 2).mul CQ.mu).mul (S _))
  | ob σ x =>
    simp only [AM.W, am_tgt]
    refine CQ.sum _ fun β => ?_
    by_cases h : β.tgt = σ
    · simp only [h, if_true]; exact S _
    · simp only [h, if_false]; exact CQ.zero
  | _ => simp only [AM.W]; exact S _

theorem CQ.phi (j : Gate USt UBr URg) : CQ fun T => T.net.φ j := by
  change CQ fun _ => (phiG j : ℝ)
  cases j with
  | mem σ x => cases x <;> simp only [phiG] <;> cq
  | _ => simp only [phiG]; cq

theorem CQ.sig {ι : Type} [DecidableEq ι] (j : Crd ι) (k : ℕ) : CQ fun _ => (Net.sig (Pi.single j (1 : ℝ)) k : ℝ) := by
  have : ∀ k, CQ fun _ => (Net.qq (Pi.single j (1 : ℝ)) k : ℝ) := fun k => by
    unfold Net.qq; split_ifs
    exacts [CQ.single _ _, CQ.single _ _, CQ.zero]
  unfold Net.sig; exact (CQ.ofNat 25).mul ((this _).sub (this _))

theorem net_lev (T : TM) (j : Gate USt UBr URg) : T.net.lev j = j.lev := rfl

/-- All entries of the reflection matrix. -/
theorem CQ.mat (i j : Crd (Gate USt UBr URg)) : CQ fun T => T.net.mat i j := by
  have hA : CQ fun T => T.net.A := CQ.A
  have bS : CQ fun T => T.net.bS := by unfold Net.bS; exact CQ.sum _ CQ.bb
  have wS : CQ fun T => T.net.wS := by unfold Net.wS; exact CQ.sum _ fun j => CQ.sum _ fun i => CQ.ww j i
  have φS : CQ fun T => T.net.φS := by unfold Net.φS; exact CQ.sum _ CQ.phi
  have M : CQ fun T => T.net.M := by unfold Net.M; cq
  have η : CQ fun T => T.net.η := by unfold Net.η; cq
  have Q : CQ fun T => T.net.Q := by unfold Net.Q; cq
  have lam : CQ fun T => T.net.lam := by unfold Net.lam; cq
  have Lb : CQ fun T => T.net.Lb := by unfold Net.Lb; exact CQ.sum _ fun j => lam.add (CQ.bb j)
  have om : CQ fun T => T.net.om := by unfold Net.om; cq
  have D : CQ fun T => T.net.D := by unfold Net.D; cq
  have Mc : CQ fun T => T.net.Mc := by unfold Net.Mc; cq
  have B : CQ fun T => T.net.B := by unfold Net.B; cq
  have S := CQ.single (κ := Crd (Gate USt UBr URg)) j
  have G := CQ.sig j
  have ds : ∀ k, CQ fun T => T.net.ds (Pi.single j 1) k := fun k => by
    unfold Net.ds; simp only [net_lev]; exact ((S _).add (S _)).sub (D.mul (G _))
  unfold Net.mat
  cases i with
  | C0 => simp only [Net.row]; exact (S _).add ((CQ.one.add B).mul (S _))
  | C1 =>
    simp only [Net.row]
    exact ((S _).add ((CQ.one.add (CQ.one.div ((CQ.ofNat 2).mul B))).mul (S _))).add ((M.div B).mul (S _))
  | C2 => simp only [Net.row]; exact (S _).add ((CQ.ofNat 2).mul (S _))
  | T k => simp only [Net.row]; exact ((S _).add ((((CQ.nat _).add CQ.one).div (CQ.ofNat 25)).mul B |>.mul (S _))).sub (S _)
  | s k => exact ds k
  | z k =>
    simp only [Net.row, net_lev]
    exact (((S _).add (CQ.sum _ fun i => (CQ.ww k i).mul (ds i))).sub (lam.mul (G _))).sub ((CQ.bb k).mul ((G _).sub (G _)))
  | c => simp only [Net.row]; exact ((S _).sub (CQ.sum _ fun i => (CQ.phi i).mul (ds i))).sub (η.mul (G _))
end entries
end Orthant
