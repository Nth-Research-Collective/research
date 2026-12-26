import Orthant.TM
import Orthant.CircuitVal

/-! # The universal affine machine: definition (Sections 6.1 and 6.2 of the paper) -/

namespace Orthant
open Set

/-- States. `C true, C false` are `C_U, C_V` of the paper, and `E true, E false` are `E_U, E_V`. -/
inductive USt | A | C (x : Bool) | D | F | E (x : Bool)
  deriving DecidableEq, Fintype
/-- Branches, in the order of Table 3: `1` is the loop, `0` the exit, `Em` the exit at the end marker. -/
inductive UBr | A1 (t : Bool) | A0 (t : Bool) | C1 (x : Bool) | C0 (x : Bool) | D1 | D0 | F (t : Bool)
  | E1 (x : Bool) | E0 (x : Bool) | Em (x : Bool)
  deriving DecidableEq, Fintype
/-- Registers: `X true = U`, `X false = V`. -/
inductive URg | X (x : Bool) | I | W
  deriving DecidableEq, Fintype

theorem card_USt : Fintype.card USt = 7 := by decide
theorem card_UBr : Fintype.card UBr = 18 := by decide
theorem card_URg : Fintype.card URg = 4 := by decide

section defs
variable {𝕜 : Type} [Field 𝕜] (s q : ℕ)

def kp : ℕ := s + q + 2
/-- `ι = 1/𝗅`. -/
def io : 𝕜 := 1 / ((kp s q : 𝕜) * (q * s))
/-- `𝖻 = 𝗌 + 1`. -/
def bs : 𝕜 := s + 1

def bt (t : Bool) : 𝕜 := if t then 1 else 0
/-- `⟨𝗐; x⟩₂`. -/
def wd : List Bool → 𝕜 → 𝕜
  | [], x => x
  | t :: l, x => (bt t + 1 / 4 + wd l x / 2) / 2

def UBr.src : UBr → USt
  | .A1 _ => .A | .A0 _ => .A | .C1 x => .C x | .C0 x => .C x | .D1 => .D | .D0 => .D | .F _ => .F
  | .E1 x => .E x | .E0 x => .E x | .Em x => .E x
def UBr.tgt : UBr → USt
  | .A1 _ => .A | .A0 t => .C t | .C1 x => .C x | .C0 _ => .D | .D1 => .D | .D0 => .F | .F t => .E !t
  | .E1 x => .E x | .E0 _ => .A | .Em _ => .A

/-- The boxes of Table 3: lower and upper end. -/
def box : UBr → URg → 𝕜 × 𝕜
  | .A1 _, .I => (5 / 4 * io s q, (kp s q * (q * s - 1) + 3 / 4) * io s q)
  | .A0 _, .I => (1 / 4 * io s q, 3 / 4 * io s q)
  | .D1, .I => (1 / 4 * io s q, (kp s q * (s * (q - 2)) + 3 / 4) * io s q)
  | .E1 _, .I => (1 / 4 * io s q, (kp s q * (q * s - 2) + 3 / 4) * io s q)
  | .A1 t, .W => (bt t / 2 + 1 / 8, bt t / 2 + 3 / 8)
  | .A0 t, .W => (bt t / 2 + 1 / 8, bt t / 2 + 3 / 8)
  | .C1 _, .W => (5 / 8, 7 / 8)
  | .C0 _, .W => (1 / 8, 3 / 8)
  | .D1, .W => (5 / 8, 7 / 8)
  | .D0, .W => (1 / 8, 3 / 8)
  | .F t, .W => (bt t / 2 + 1 / 8, bt t / 2 + 3 / 8)
  | .C1 x, .X y => if x = y then (1 / 4 / bs s, (s - 2 + 3 / 4) / bs s) else (0, 1)
  | .E1 x, .X y => if x = y then (5 / 4 / bs s, (s - 1 + 3 / 4) / bs s) else (0, 1)
  | .E0 x, .X y => if x = y then (1 / 4 / bs s, 3 / 4 / bs s) else (0, 1)
  | .Em x, .X y => if x = y then ((s + 1 / 4) / bs s, (s + 3 / 4) / bs s) else (0, 1)
  | _, _ => (0, 1)

/-- The updates of Table 3: slope and shift. -/
def upd (w : List Bool) : UBr → URg → 𝕜 × 𝕜
  | .A1 _, .I => (1, -io s q)
  | .C0 _, .I => (io s q / 2, io s q / 4)
  | .D1, .I => (1, kp s q * s * io s q)
  | .E1 _, .I => (1, kp s q * io s q)
  | .A1 t, .W => (4, -(2 * bt t) - 1 / 2)
  | .A0 t, .W => (4, -(2 * bt t) - 1 / 2)
  | .C1 _, .W => (4, -(5 / 2))
  | .C0 _, .W => (4, -(1 / 2))
  | .D1, .W => (4, -(5 / 2))
  | .D0, .W => (4, -(1 / 2))
  | .F _, .W => ((1 / 4) ^ w.length, wd w 0)
  | .A0 x, .X y => if x = y then (1 / (2 * bs s), 1 / (4 * bs s)) else (1, 0)
  | .C1 x, .X y => if x = y then (1, 1 / bs s) else (1, 0)
  | .E1 x, .X y => if x = y then (1, -(1 / bs s)) else (1, 0)
  | .E0 x, .X y => if x = y then (2 * bs s, -(1 / 2)) else (1, 0)
  | .Em x, .X y => if x = y then (1 / 2, (s + 1 / 2) / (2 * bs s)) else (1, 0)
  | _, _ => (1, 0)

/-- The universal affine machine. -/
def uni (w : List Bool) : AM 𝕜 USt UBr URg where
  src := UBr.src
  tgt := UBr.tgt
  lo β i := (box s q β i).1
  hi β i := (box s q β i).2
  a β i := (upd s q w β i).1
  c β i := (upd s q w β i).2

/-- `δ/8`, with `δ = ι/100`. -/
def thU : 𝕜 := io s q / 800
end defs

theorem wd_eq (w : List Bool) (x : ℝ) : wd w x = (1 / 4) ^ w.length * x + wd w 0 := by
  induction w with
  | nil => simp [wd]
  | cons t l ih => simp only [wd, List.length_cons, pow_succ]; rw [ih]; ring

/-- Basic size facts. -/
theorem sizes {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q) : (2 : ℝ) ≤ s ∧ (2 : ℝ) ≤ q ∧ (0 : ℝ) < io s q ∧ (0 : ℝ) < 1 / bs s ∧
    (io s q : ℝ) * (kp s q * (q * s)) = 1 ∧ (1 / bs s : ℝ) * (s + 1) = 1 ∧ (io s q : ℝ) ≤ 1 / bs s ∧ (6 : ℝ) ≤ kp s q ∧
    (4 : ℝ) ≤ q * s := by
  have h1 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h3 : (6 : ℝ) ≤ kp s q := by unfold kp; push_cast; linarith
  have h4 : (4 : ℝ) ≤ q * s := by nlinarith
  have h5 : (s : ℝ) + 1 ≤ kp s q := by unfold kp; push_cast; linarith
  have h6 : (0 : ℝ) < kp s q * (q * s) := by positivity
  refine ⟨h1, h2, by unfold io; positivity, by unfold bs; positivity, by unfold io; field_simp, by unfold bs; field_simp,
    ?_, h3, h4⟩
  unfold io bs
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

set_option maxHeartbeats 1600000 in
theorem uni_fits {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q) (w : List Bool) {A : ℝ} (hA : 2 ≤ A) :
    Fits (uni s q w) A (thU s q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sizes hs hq
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = io s q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / bs s := ⟨_, rfl⟩
  have db : ∀ x : ℝ, x / bs s = x * b := fun x => by rw [hb]; ring
  have b3 : b ≤ 1 / 3 := by rw [hb]; unfold bs; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [← hi] at h3 h5 h7
  rw [← hb] at h4 h6 h7
  have h5' : i * (kp s q * (q * s)) = i * kp s q * (q * s) := by ring
  have ik : 0 < i * kp s q := by positivity
  have i4 : i * kp s q * 4 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h9 ik.le; linarith
  have i6 : i * 6 ≤ i * kp s q := mul_le_mul_of_nonneg_left h8 h3.le
  have iks : i * kp s q * s * 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ i * kp s q * s); linarith
  have iks0 : i * 12 ≤ i * kp s q * s := by nlinarith
  have hl : (0 : ℝ) ≤ wd w 0 := by
    induction w with
    | nil => simp [wd]
    | cons t l ih => simp only [wd]; have : (0 : ℝ) ≤ bt t := by unfold bt; split_ifs <;> norm_num
                     positivity
  have bt0 : ∀ t, (0 : ℝ) ≤ bt t ∧ (bt t : ℝ) ≤ 1 := fun t => by cases t <;> simp [bt]
  refine ⟨fun β r => ?_, fun β r => ?_, fun β r => ?_, fun β r => ?_, hA, ?_, ?_, fun β β' hne hsrc => ?_⟩
  · cases β <;> cases r <;> simp only [uni, box, ← hi] <;> (try split_ifs) <;> (try simp only [db]) <;>
      first | positivity | linarith [(bt0 ‹_›).1]
  · cases β <;> cases r <;> simp only [uni, box, ← hi] <;> (try split_ifs) <;> (try simp only [db]) <;>
      linarith
  · cases β <;> cases r <;> simp only [uni, box, ← hi] <;> (try split_ifs) <;> (try simp only [db]) <;>
      first | linarith | linarith [(bt0 ‹_›).2]
  · cases β <;> cases r <;> simp only [uni, upd, ← hi] <;> (try split_ifs) <;>
      first | positivity | (unfold bs; positivity)
  · unfold thU; rw [← hi]; positivity
  · unfold thU; rw [← hi]; linarith
  · have t24 : 24 * (thU s q : ℝ) = 3 / 100 * i := by unfold thU; rw [← hi]; ring
    rw [t24]
    have bits : ∀ t t', t ≠ t' → bt t / 2 + 3 / 8 + 3 / 100 * i ≤ bt t' / 2 + 1 / 8 ∨
        bt t' / 2 + 3 / 8 + 3 / 100 * i ≤ bt t / 2 + 1 / 8 := fun t t' h => by
      cases t <;> cases t' <;> simp only [bt, ne_eq, not_true_eq_false, reduceCtorEq, if_true, if_false] at h ⊢ <;>
        first | (left; linarith) | (right; linarith)
    cases β <;> cases β' <;>
      simp only [uni, UBr.src, reduceCtorEq, USt.C.injEq, USt.E.injEq] at hsrc <;>
      (try subst hsrc)
    case A1.A1 t t' => exact ⟨.W, bits t t' fun h => hne (by rw [h])⟩
    case A0.A0 t t' => exact ⟨.W, bits t t' fun h => hne (by rw [h])⟩
    case F.F t t' => exact ⟨.W, bits t t' fun h => hne (by rw [h])⟩
    case A1.A0 => exact ⟨.I, Or.inr (by simp only [uni, box, ← hi]; linarith)⟩
    case A0.A1 => exact ⟨.I, Or.inl (by simp only [uni, box, ← hi]; linarith)⟩
    case C1.C0 => exact ⟨.W, Or.inr (by simp only [uni, box]; linarith)⟩
    case C0.C1 => exact ⟨.W, Or.inl (by simp only [uni, box]; linarith)⟩
    case D1.D0 => exact ⟨.W, Or.inr (by simp only [uni, box]; linarith)⟩
    case D0.D1 => exact ⟨.W, Or.inl (by simp only [uni, box]; linarith)⟩
    case E1.E0 x => exact ⟨.X x, Or.inr (by simp only [uni, box, if_true, db]; linarith)⟩
    case E0.E1 x => exact ⟨.X x, Or.inl (by simp only [uni, box, if_true, db]; linarith)⟩
    case E1.Em x => exact ⟨.X x, Or.inl (by simp only [uni, box, if_true, db]; linarith)⟩
    case Em.E1 x => exact ⟨.X x, Or.inr (by simp only [uni, box, if_true, db]; linarith)⟩
    case E0.Em x => exact ⟨.X x, Or.inl (by simp only [uni, box, if_true, db]; linarith)⟩
    case Em.E0 x => exact ⟨.X x, Or.inr (by simp only [uni, box, if_true, db]; linarith)⟩
    all_goals exact absurd rfl hne

end Orthant
