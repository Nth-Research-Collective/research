import BinaryCRA
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Range
import Mathlib.Basic.Finite.Prod

namespace RegexDFA

open Counter (Op atom)
open BinaryCRA (OpDFA)

/-! ### Left-quotient finiteness for every regular expression -/

private theorem append_split {α : Type*} {a b x y : List α} (h : a ++ b = x ++ y) :
    (∃ u, a = x ++ u ∧ y = u ++ b) ∨ (∃ u, x = a ++ u ∧ b = u ++ y) := by
  induction a generalizing x with
  | nil =>
    right
    exact ⟨x, rfl, by simpa using h⟩
  | cons c a ih =>
    cases x with
    | nil =>
      left
      exact ⟨c :: a, rfl, by simpa using h.symm⟩
    | cons d x =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h'⟩ := h
      rcases ih h' with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · left; exact ⟨u, rfl, rfl⟩
      · right; exact ⟨u, rfl, rfl⟩

private theorem finite_leftQuotient_zero {α : Type*} :
    (Set.range (0 : Language α).leftQuotient).Finite := by
  refine (Set.finite_singleton (0 : Language α)).subset ?_
  rintro _ ⟨x, rfl⟩
  ext y
  simp [Language.mem_leftQuotient]

private theorem finite_leftQuotient_one {α : Type*} :
    (Set.range (1 : Language α).leftQuotient).Finite := by
  refine ((Set.finite_singleton (1 : Language α)).insert 0).subset ?_
  rintro _ ⟨x, rfl⟩
  cases x with
  | nil =>
    right
    ext y
    simp
  | cons a xs =>
    left
    ext y
    simp [Language.mem_leftQuotient, Language.mem_one]

private theorem finite_leftQuotient_char {α : Type*} (a : α) :
    (Set.range ({[a]} : Language α).leftQuotient).Finite := by
  refine (((Set.finite_singleton ({[a]} : Language α)).insert 1).insert 0).subset ?_
  rintro _ ⟨x, rfl⟩
  cases x with
  | nil =>
    right; right
    ext y
    simp
  | cons b xs =>
    cases xs with
    | nil =>
      by_cases h : b = a
      · subst h
        right; left
        ext y
        change ([b] ++ y = [b]) ↔ y = []
        simp
      · left
        ext y
        change ([b] ++ y = [a]) ↔ False
        simp [h]
    | cons c ys =>
      left
      ext y
      change ((b :: c :: ys) ++ y = [a]) ↔ False
      simp

private theorem finite_image2 {α β γ : Type*} (f : α → β → γ) {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) : (⋃ a ∈ s, f a '' t).Finite := by
  have : Finite s := hs
  have : Finite t := ht
  refine (Set.finite_range fun p : s × t => f p.1.1 p.2.1).subset ?_
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

private theorem finite_leftQuotient_add {α : Type*} {L₁ L₂ : Language α}
    (h₁ : (Set.range L₁.leftQuotient).Finite) (h₂ : (Set.range L₂.leftQuotient).Finite) :
    (Set.range (L₁ + L₂).leftQuotient).Finite := by
  refine (finite_image2 (· + ·) h₁ h₂).subset ?_
  rintro _ ⟨x, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨L₁.leftQuotient x, ⟨x, rfl⟩, L₂.leftQuotient x, ⟨x, rfl⟩, ?_⟩
  ext y
  simp [Language.mem_leftQuotient, Language.mem_add]

private theorem finite_leftQuotient_mul {α : Type*} {L₁ L₂ : Language α}
    (h₁ : (Set.range L₁.leftQuotient).Finite) (h₂ : (Set.range L₂.leftQuotient).Finite) :
    (Set.range (L₁ * L₂).leftQuotient).Finite := by
  let F : Language α → Set (Language α) → Language α :=
    fun K S => K * L₂ + ⨆ M ∈ S, M
  refine (finite_image2 F h₁ (Set.Finite.powerset h₂)).subset ?_
  rintro _ ⟨x, rfl⟩
  let S : Set (Language α) := {M | ∃ u v, u ++ v = x ∧ u ∈ L₁ ∧ L₂.leftQuotient v = M}
  have hS : S ∈ (Set.range L₂.leftQuotient).powerset := by
    rintro M ⟨_, v, _, _, rfl⟩
    exact ⟨v, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨L₁.leftQuotient x, ⟨x, rfl⟩, S, hS, ?_⟩
  ext y
  change y ∈ L₁.leftQuotient x * L₂ ∨ y ∈ (⨆ M ∈ S, M : Language α) ↔ x ++ y ∈ L₁ * L₂
  simp only [Language.mem_mul, Language.mem_leftQuotient, Language.mem_iSup]
  constructor
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨M, ⟨u, v, huv, hu, rfl⟩, hy⟩)
    · exact ⟨x ++ u, hu, v, hv, by simp [List.append_assoc]⟩
    · exact ⟨u, hu, v ++ y, hy, by rw [← List.append_assoc, huv]⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases append_split hab with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    · left
      exact ⟨u, ha, b, hb, rfl⟩
    · right
      exact ⟨L₂.leftQuotient u, ⟨a, u, rfl, ha, rfl⟩, hb⟩

private theorem kstar_flatten_split {α : Type*} {L : Language α}
    (S : List (List α)) (hS : ∀ s ∈ S, s ∈ L) :
    ∀ {x y : List α}, S.flatten = x ++ y →
      (x ∈ KStar.kstar L ∧ y ∈ KStar.kstar L) ∨
      ∃ u x' y₁ y₂, u ++ x' = x ∧ y₁ ++ y₂ = y ∧ u ∈ KStar.kstar L ∧
        x' ++ y₁ ∈ L ∧ y₂ ∈ KStar.kstar L := by
  induction S with
  | nil =>
    intro x y h
    have hxy : x = [] ∧ y = [] := List.append_eq_nil_iff.mp h.symm
    left
    rw [hxy.1, hxy.2]
    exact ⟨Language.nil_mem_kstar L, Language.nil_mem_kstar L⟩
  | cons s S ih =>
    intro x y h
    have hs : s ∈ L := hS s List.mem_cons_self
    have hS' : ∀ t ∈ S, t ∈ L := fun t ht => hS t (List.mem_cons_of_mem s ht)
    rw [List.flatten_cons] at h
    rcases append_split h with ⟨u, rfl, rfl⟩ | ⟨u, rfl, hSflat⟩
    · right
      exact ⟨[], x, u, S.flatten, rfl, rfl, Language.nil_mem_kstar L, hs,
        Language.join_mem_kstar hS'⟩
    · rcases ih hS' hSflat with ⟨hu, hy⟩ | ⟨u', x', y₁, y₂, hux, hy, hu', hx', hy₂⟩
      · left
        have hsu : s ++ u ∈ KStar.kstar L := by
          obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hu
          exact Language.mem_kstar.mpr ⟨s :: T, rfl, by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hs
            · exact hT t ht'⟩
        exact ⟨hsu, hy⟩
      · right
        have hsu' : s ++ u' ∈ KStar.kstar L := by
          obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hu'
          exact Language.mem_kstar.mpr ⟨s :: T, rfl, by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hs
            · exact hT t ht'⟩
        exact ⟨s ++ u', x', y₁, y₂, by rw [List.append_assoc, hux], hy, hsu', hx', hy₂⟩

private theorem finite_leftQuotient_kstar {α : Type*} {L : Language α}
    (h : (Set.range L.leftQuotient).Finite) :
    (Set.range (KStar.kstar L).leftQuotient).Finite := by
  let F : Bool → Set (Language α) → Language α :=
    fun b S => (if b then KStar.kstar L else 0) + ⨆ M ∈ S, M * KStar.kstar L
  refine (finite_image2 F (Set.finite_univ : Set.Finite (Set.univ : Set Bool))
    (Set.Finite.powerset h)).subset ?_
  rintro _ ⟨x, rfl⟩
  classical
  let b : Bool := decide (x ∈ KStar.kstar L)
  let S : Set (Language α) :=
    {M | ∃ u x', u ++ x' = x ∧ u ∈ KStar.kstar L ∧ L.leftQuotient x' = M}
  have hS : S ∈ (Set.range L.leftQuotient).powerset := by
    rintro M ⟨_, x', _, _, rfl⟩
    exact ⟨x', rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨b, Set.mem_univ _, S, hS, ?_⟩
  ext y
  change y ∈ (if b then KStar.kstar L else 0) ∨
      y ∈ (⨆ M ∈ S, M * KStar.kstar L : Language α) ↔
    x ++ y ∈ KStar.kstar L
  simp only [Language.mem_iSup, Language.mem_mul]
  constructor
  · rintro (h1 | ⟨M, ⟨u, x', hux, hu, rfl⟩, y₁, hy₁, y₂, hy₂, rfl⟩)
    · by_cases hx : x ∈ KStar.kstar L
      · have hy : y ∈ KStar.kstar L := by simpa [b, hx] using h1
        obtain ⟨T₁, rfl, hT₁⟩ := Language.mem_kstar.mp hx
        obtain ⟨T₂, rfl, hT₂⟩ := Language.mem_kstar.mp hy
        exact Language.mem_kstar.mpr ⟨T₁ ++ T₂, by simp, fun t ht => by
          rcases List.mem_append.mp ht with h | h
          · exact hT₁ t h
          · exact hT₂ t h⟩
      · simp [b, hx] at h1
    · obtain ⟨T₁, rfl, hT₁⟩ := Language.mem_kstar.mp hu
      obtain ⟨T₂, rfl, hT₂⟩ := Language.mem_kstar.mp hy₂
      have heq : x ++ (y₁ ++ T₂.flatten) = (T₁ ++ (x' ++ y₁) :: T₂).flatten := by
        rw [← hux]
        simp [List.append_assoc]
      exact Language.mem_kstar.mpr ⟨T₁ ++ (x' ++ y₁) :: T₂, heq, fun t ht => by
        rcases List.mem_append.mp ht with h | h
        · exact hT₁ t h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hy₁
          · exact hT₂ t h'⟩
  · intro hxy
    obtain ⟨T, hTflat, hT⟩ := Language.mem_kstar.mp hxy
    rcases kstar_flatten_split T hT hTflat.symm with ⟨hx, hy⟩ | ⟨u, x', y₁, y₂, hux, hy, hu, hx', hy₂⟩
    · left
      simp [b, hx, hy]
    · right
      exact ⟨L.leftQuotient x', ⟨u, x', hux, hu, rfl⟩, y₁, hx', y₂, hy₂, hy⟩

theorem matches'_isRegular {α : Type*} (r : RegularExpression α) : r.matches'.IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  induction r with
  | zero => exact finite_leftQuotient_zero
  | epsilon => exact finite_leftQuotient_one
  | char a => exact finite_leftQuotient_char a
  | plus P Q ihP ihQ => exact finite_leftQuotient_add ihP ihQ
  | comp P Q ihP ihQ => exact finite_leftQuotient_mul ihP ihQ
  | star P ihP => exact finite_leftQuotient_kstar ihP

theorem exists_opDFA (r : RegularExpression (Op Bool)) :
    ∃ D : OpDFA, ∀ w, D.accepts w ↔ w ∈ r.matches' := by
  classical
  obtain ⟨σ, hfin, M, hM⟩ := matches'_isRegular r
  have : Fintype σ := hfin
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let e0 : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let e : σ ≃ Fin (Fintype.card σ) := e0.trans (Equiv.swap (e0 M.start) ⟨0, hpos⟩)
  have heStart : e M.start = ⟨0, hpos⟩ := by simp [e]
  let D : OpDFA :=
    { size := Fintype.card σ
      hpos := hpos
      step := fun q a => e (M.step (e.symm q) a)
      accept := fun q => decide (e.symm q ∈ M.accept) }
  have heval : ∀ (q : σ) (w : List (Op Bool)),
      D.eval (e q) w = e (M.evalFrom q w) := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [OpDFA.eval, DFA.evalFrom, List.foldl_cons]
      have hstep : D.step (e q) a = e (M.step q a) := by simp [D]
      rw [hstep]
      exact ih (M.step q a)
  refine ⟨D, fun w => ?_⟩
  rw [← hM]
  change D.accept (D.eval ⟨0, hpos⟩ w) = true ↔ M.eval w ∈ M.accept
  rw [← heStart, heval]
  simp [D, DFA.eval]

/-! ### Prefix-extended DFA for `(atom (.inc false) ^ k) * p` -/

def prefixDFA (D : OpDFA) (k : ℕ) (hk : 0 < k) : OpDFA where
  size := k + D.size + 1
  hpos := by omega
  step q a :=
    if h1 : q.val < k then
      if a = .inc false then ⟨q.val + 1, by omega⟩
      else ⟨k + D.size, by omega⟩
    else if h2 : q.val < k + D.size then
      ⟨k + (D.step ⟨q.val - k, by omega⟩ a).val, by
        have := (D.step ⟨q.val - k, by omega⟩ a).isLt; omega⟩
    else
      ⟨k + D.size, by omega⟩
  accept q :=
    if h : k ≤ q.val ∧ q.val < k + D.size then
      D.accept ⟨q.val - k, by omega⟩
    else
      false

private theorem prefixDFA_sink (D : OpDFA) (k : ℕ) (hk : 0 < k) (w : List (Op Bool)) :
    (prefixDFA D k hk).eval ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ w =
      ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (prefixDFA D k hk).eval ((prefixDFA D k hk).step ⟨k + D.size, _⟩ a) w = _
    have hs : (prefixDFA D k hk).step ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ a =
        ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ := by
      apply Fin.ext
      dsimp [prefixDFA]
      have h1 : ¬ (k + D.size < k) := by omega
      have h2 : ¬ (k + D.size < k + D.size) := by omega
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
    rw [hs, ih]

private theorem prefixDFA_eval_core (D : OpDFA) (k : ℕ) (hk : 0 < k)
    (q : Fin D.size) (w : List (Op Bool)) :
    (prefixDFA D k hk).eval ⟨k + q.val, by dsimp [prefixDFA]; omega⟩ w =
      ⟨k + (D.eval q w).val, by dsimp [prefixDFA]; have := (D.eval q w).isLt; omega⟩ := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (prefixDFA D k hk).eval ((prefixDFA D k hk).step ⟨k + q.val, _⟩ a) w = _
    have hs : (prefixDFA D k hk).step ⟨k + q.val, by dsimp [prefixDFA]; omega⟩ a =
        ⟨k + (D.step q a).val, by dsimp [prefixDFA]; have := (D.step q a).isLt; omega⟩ := by
      apply Fin.ext
      dsimp [prefixDFA]
      have h1 : ¬ (k + q.val < k) := by omega
      have h2 : k + q.val < k + D.size := by have := q.isLt; omega
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
      dsimp only
      have hsub : (⟨k + q.val - k, by omega⟩ : Fin D.size) = q := by apply Fin.ext; simp
      rw [hsub]
    rw [hs]
    exact ih (D.step q a)

private theorem prefixDFA_eval_prefix (D : OpDFA) (k : ℕ) (hk : 0 < k) (i : ℕ) (hi : i ≤ k) :
    (prefixDFA D k hk).eval ⟨0, (prefixDFA D k hk).hpos⟩ (List.replicate i (.inc false)) =
      ⟨i, by dsimp [prefixDFA]; omega⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ', OpDFA.eval_append, ih (by omega)]
    change (prefixDFA D k hk).step ⟨i, _⟩ (.inc false) = _
    apply Fin.ext
    dsimp [prefixDFA]
    have h1 : i < k := by omega
    rw [dite_eq_left_of_eq_true (eq_true h1)]

private theorem prefixDFA_eval_lt_prefix (D : OpDFA) (k : ℕ) (hk : 0 < k)
    (i : ℕ) (w : List (Op Bool)) (hi : i + w.length < k) :
    (prefixDFA D k hk).eval ⟨i, by dsimp [prefixDFA]; omega⟩ w =
      ⟨i + w.length, by dsimp [prefixDFA]; omega⟩ ∨
    (prefixDFA D k hk).eval ⟨i, by dsimp [prefixDFA]; omega⟩ w =
      ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ := by
  induction w generalizing i with
  | nil => left; rfl
  | cons a w ih =>
    change (prefixDFA D k hk).eval ((prefixDFA D k hk).step ⟨i, _⟩ a) w = _ ∨
      (prefixDFA D k hk).eval ((prefixDFA D k hk).step ⟨i, _⟩ a) w = _
    by_cases ha : a = .inc false
    · subst ha
      have hs : (prefixDFA D k hk).step ⟨i, by dsimp [prefixDFA]; omega⟩ (.inc false) =
          ⟨i + 1, by dsimp [prefixDFA]; omega⟩ := by
        apply Fin.ext
        dsimp [prefixDFA]
        have h1 : i < k := by simp at hi; omega
        rw [dite_eq_left_of_eq_true (eq_true h1)]
      rw [hs]
      rcases ih (i + 1) (by simp at hi; omega) with h | h
      · left
        have heq : i + 1 + w.length = i + (Op.inc false :: w).length := by simp; omega
        simpa [heq] using h
      · right; exact h
    · have hs : (prefixDFA D k hk).step ⟨i, by dsimp [prefixDFA]; omega⟩ a =
          ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ := by
        apply Fin.ext
        dsimp [prefixDFA]
        have h1 : i < k := by simp at hi; omega
        rw [dite_eq_left_of_eq_true (eq_true h1)]
        simp [ha]
      rw [hs, prefixDFA_sink]
      right; rfl

private theorem prefixDFA_prefix_eq (D : OpDFA) (k : ℕ) (hk : 0 < k)
    (i : ℕ) (u : List (Op Bool)) (hu : i + u.length = k) :
    (u = List.replicate u.length (.inc false) ∧
      (prefixDFA D k hk).eval ⟨i, by dsimp [prefixDFA]; omega⟩ u =
        ⟨k, by dsimp [prefixDFA]; omega⟩) ∨
    (prefixDFA D k hk).eval ⟨i, by dsimp [prefixDFA]; omega⟩ u =
      ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ := by
  induction u generalizing i with
  | nil =>
    left
    have hik : i = k := by simp at hu; omega
    subst hik
    exact ⟨rfl, rfl⟩
  | cons a u ih =>
    change _ ∨ (prefixDFA D k hk).eval ((prefixDFA D k hk).step ⟨i, _⟩ a) u = _
    by_cases ha : a = .inc false
    · subst ha
      have hs : (prefixDFA D k hk).step ⟨i, by dsimp [prefixDFA]; omega⟩ (.inc false) =
          ⟨i + 1, by dsimp [prefixDFA]; simp at hu; omega⟩ := by
        apply Fin.ext
        dsimp [prefixDFA]
        have h1 : i < k := by simp at hu; omega
        rw [dite_eq_left_of_eq_true (eq_true h1)]
      rcases ih (i + 1) (by simp at hu; omega) with ⟨hrep, hev⟩ | hsink
      · left
        refine ⟨?_, ?_⟩
        · rw [List.length_cons, List.replicate_succ, ← hrep]
        · change (prefixDFA D k hk).eval ((prefixDFA D k hk).step ⟨i, _⟩ (.inc false)) u = _
          rw [hs, hev]
      · right
        rw [hs, hsink]
    · have hs : (prefixDFA D k hk).step ⟨i, by dsimp [prefixDFA]; omega⟩ a =
          ⟨k + D.size, by dsimp [prefixDFA]; omega⟩ := by
        apply Fin.ext
        dsimp [prefixDFA]
        have h1 : i < k := by simp at hu; omega
        rw [dite_eq_left_of_eq_true (eq_true h1)]
        simp [ha]
      right
      rw [hs, prefixDFA_sink]

theorem mem_atom_pow_matches' (a : Op Bool) (k : ℕ) (w : List (Op Bool)) :
    w ∈ (atom a ^ k).matches' ↔ w = List.replicate k a := by
  induction k generalizing w with
  | zero =>
    simp [Language.mem_one]
  | succ k ih =>
    rw [RegularExpression.matches'_pow, pow_succ, Language.mem_mul,
      ← RegularExpression.matches'_pow, RegularExpression.matches'_char]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [ih] at hu
      have hv' : v = [a] := hv
      rw [hu, hv', List.replicate_succ']
    · rintro rfl
      exact ⟨List.replicate k a, (ih _).mpr rfl, [a], rfl, (List.replicate_succ' ..).symm⟩

theorem prefixDFA_accepts_iff (D : OpDFA) (p : Counter.Frag Bool)
    (hD : ∀ w, D.accepts w ↔ w ∈ p.matches') (k : ℕ) (hk : 0 < k) (w : List (Op Bool)) :
    (prefixDFA D k hk).accepts w ↔ w ∈ ((atom (.inc false) ^ k) * p).matches' := by
  rw [RegularExpression.matches'_mul, Language.mem_mul]
  constructor
  · intro hacc
    by_cases hlen : w.length < k
    · rcases prefixDFA_eval_lt_prefix D k hk 0 w (by omega) with h | h
      · unfold OpDFA.accepts at hacc
        rw [h] at hacc
        dsimp [prefixDFA] at hacc
        have hnot : ¬ (k ≤ 0 + w.length ∧ 0 + w.length < k + D.size) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)] at hacc
        exact absurd hacc (by decide)
      · unfold OpDFA.accepts at hacc
        rw [h] at hacc
        dsimp [prefixDFA] at hacc
        have hnot : ¬ (k ≤ k + D.size ∧ k + D.size < k + D.size) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)] at hacc
        exact absurd hacc (by decide)
    · have hge : k ≤ w.length := by omega
      let u := w.take k
      let v := w.drop k
      have huv : u ++ v = w := List.take_append_drop k w
      have hulen : u.length = k := List.length_take_of_le hge
      rcases prefixDFA_prefix_eq D k hk 0 u (by omega) with ⟨hrep, hev⟩ | hsink
      · refine ⟨u, (mem_atom_pow_matches' (.inc false) k u).mpr (by rw [← hulen]; exact hrep),
          v, (hD v).mp ?_, huv⟩
        unfold OpDFA.accepts at hacc
        rw [← huv, OpDFA.eval_append, hev] at hacc
        have hcore := prefixDFA_eval_core D k hk ⟨0, D.hpos⟩ v
        have hk0 : (⟨k, by dsimp [prefixDFA]; omega⟩ : Fin (prefixDFA D k hk).size) =
            ⟨k + (⟨0, D.hpos⟩ : Fin D.size).val, by dsimp [prefixDFA]; omega⟩ := by
          apply Fin.ext; simp
        rw [hk0, hcore] at hacc
        dsimp [prefixDFA] at hacc
        have hlt : k ≤ k + (D.eval ⟨0, D.hpos⟩ v).val ∧
            k + (D.eval ⟨0, D.hpos⟩ v).val < k + D.size := by
          have := (D.eval ⟨0, D.hpos⟩ v).isLt; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt)] at hacc
        have hsub : (⟨k + (D.eval ⟨0, D.hpos⟩ v).val - k, by omega⟩ : Fin D.size) =
            D.eval ⟨0, D.hpos⟩ v := by
          apply Fin.ext; simp
        simpa [OpDFA.accepts, hsub] using hacc
      · unfold OpDFA.accepts at hacc
        rw [← huv, OpDFA.eval_append, hsink, prefixDFA_sink] at hacc
        dsimp [prefixDFA] at hacc
        have hnot : ¬ (k ≤ k + D.size ∧ k + D.size < k + D.size) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)] at hacc
        exact absurd hacc (by decide)
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_atom_pow_matches'] at hu
    subst hu
    unfold OpDFA.accepts
    rw [OpDFA.eval_append, prefixDFA_eval_prefix D k hk k le_rfl]
    have hk0 : (⟨k, by dsimp [prefixDFA]; omega⟩ : Fin (prefixDFA D k hk).size) =
        ⟨k + (⟨0, D.hpos⟩ : Fin D.size).val, by dsimp [prefixDFA]; omega⟩ := by
      apply Fin.ext; simp
    rw [hk0, prefixDFA_eval_core]
    dsimp [prefixDFA]
    have hlt : k ≤ k + (D.eval ⟨0, D.hpos⟩ v).val ∧
        k + (D.eval ⟨0, D.hpos⟩ v).val < k + D.size := by
      have := (D.eval ⟨0, D.hpos⟩ v).isLt; omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hsub : (⟨k + (D.eval ⟨0, D.hpos⟩ v).val - k, by omega⟩ : Fin D.size) =
        D.eval ⟨0, D.hpos⟩ v := by
      apply Fin.ext; simp
    rw [hsub]
    exact (hD v).mpr hv

end RegexDFA

#print axioms RegexDFA.matches'_isRegular
#print axioms RegexDFA.exists_opDFA
#print axioms RegexDFA.prefixDFA_accepts_iff
