import C01.Mesh
import C01.Main1
set_option linter.all false

/-! # A bisection of the gaps of the code space exists

At each step we bisect a gap that is at least half as long as every other gap. A gap that is never
bisected would keep all later midpoints far apart, which is impossible in `[0,1]`. -/

open Filter Topology Set
open scoped unitInterval

noncomputable section

namespace C01

def HasGap (K : Set I) : Prop := ∃ a b, IsGap K a b

lemma exists_long_gap {K : Set I} (h : HasGap K) : ∃ q : I × I, IsGap K q.1 q.2 ∧
    ∀ a b, IsGap K a b → (b : ℝ) - a ≤ 2 * ((q.2 : ℝ) - q.1) := by
  let S : Set ℝ := {t | ∃ a b, IsGap K a b ∧ t = (b : ℝ) - a}
  obtain ⟨a0, b0, h0⟩ := h
  have hb : BddAbove S := ⟨1, by rintro _ ⟨a, b, -, rfl⟩; have := a.2.1; have := b.2.2; linarith⟩
  have hpos : 0 < sSup S := (sub_pos.2 (show (a0 : ℝ) < b0 from h0.2.2.1)).trans_le (le_csSup hb ⟨a0, b0, h0, rfl⟩)
  obtain ⟨_, ⟨a, b, hab, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, a0, b0, h0, rfl⟩ (half_lt_self hpos)
  exact ⟨(a, b), hab, fun c d hcd => by have := le_csSup hb ⟨c, d, hcd, rfl⟩; linarith⟩

def midpt (a b : I) : I := ⟨((a : ℝ) + b) / 2, by
  have := a.2.1; have := b.2.2; have := a.2.2; have := b.2.1; constructor <;> linarith⟩

/-- The next gap. -/
def nextGap (K : {K : Set I // HasGap K}) : I × I := (exists_long_gap K.2).choose

lemma nextGap_spec (K : {K : Set I // HasGap K}) : IsGap K.1 (nextGap K).1 (nextGap K).2 ∧
    ∀ a b, IsGap K.1 a b → (b : ℝ) - a ≤ 2 * (((nextGap K).2 : ℝ) - (nextGap K).1) := (exists_long_gap K.2).choose_spec

/-- The next set. -/
def nextSet (K : {K : Set I // HasGap K}) : {K : Set I // HasGap K} :=
  ⟨insert (midpt (nextGap K).1 (nextGap K).2) K.1, _, _, gap_left (nextGap_spec K).1 rfl⟩

theorem exists_enumeration {F : Set I} (hF : HasGap F) : ∃ y l r : ℕ → I,
    (∀ k, 1 ≤ k → IsGap (stage F y (k - 1)) (l k) (r k)) ∧ (∀ k, 1 ≤ k → (y k : ℝ) = ((l k : ℝ) + r k) / 2) ∧
    ∀ m a b, IsGap (stage F y m) a b → ∃ k, m < k ∧ l k = a ∧ r k = b := by
  let K : ℕ → {K : Set I // HasGap K} := fun m => nextSet^[m] ⟨F, hF⟩
  have hK : ∀ m, K (m + 1) = nextSet (K m) := fun m => Function.iterate_succ_apply' _ _ _
  let l : ℕ → I := fun k => (nextGap (K (k - 1))).1
  let r : ℕ → I := fun k => (nextGap (K (k - 1))).2
  let y : ℕ → I := fun k => midpt (l k) (r k)
  have hst : ∀ m, stage F y m = (K m).1 := fun m => by
    induction m with
    | zero => rw [stage_zero]; rfl
    | succ m ih => rw [stage_succ, ih, hK]; rfl
  have hgap : ∀ m, IsGap (stage F y m) (l (m + 1)) (r (m + 1)) := fun m => by rw [hst]; exact (nextGap_spec (K m)).1
  have hlong : ∀ m a b, IsGap (stage F y m) a b → (b : ℝ) - a ≤ 2 * ((r (m + 1) : ℝ) - l (m + 1)) := fun m a b h => by
    rw [hst] at h; exact (nextGap_spec (K m)).2 a b h
  have hmid : ∀ k, (y k : ℝ) = ((l k : ℝ) + r k) / 2 := fun k => rfl
  refine ⟨y, l, r, fun k hk => ?_, fun k _ => hmid k, fun m a b hab => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact hgap m
  by_contra hno
  push Not at hno
  -- the gap stays a gap
  have hstay : ∀ n, IsGap (stage F y (m + n)) a b := fun n => by
    induction n with
    | zero => exact hab
    | succ n ih =>
      rw [← add_assoc, stage_succ]
      refine ⟨Or.inr ih.1, Or.inr ih.2.1, ih.2.2.1, ?_⟩
      rintro x (rfl | hx) h
      · have hg := hgap (m + n)
        have h1 := l_lt_mid hg.2.2.1 (hmid _)
        have h2 := mid_lt_r hg.2.2.1 (hmid _)
        have e1 : l (m + n + 1) = a := le_antisymm
          (by by_contra h3; exact ih.2.2.2 _ hg.1 ⟨not_le.1 h3, h1.trans h.2⟩)
          (by by_contra h3; exact hg.2.2.2 _ ih.1 ⟨not_le.1 h3, h.1.trans h2⟩)
        have e2 : r (m + n + 1) = b := le_antisymm
          (by by_contra h3; exact hg.2.2.2 _ ih.2.1 ⟨h1.trans h.2, not_le.1 h3⟩)
          (by by_contra h3; exact ih.2.2.2 _ hg.2.1 ⟨h.1.trans h2, not_le.1 h3⟩)
        exact hno (m + n + 1) (by omega) e1 e2
      · exact ih.2.2.2 x hx h
  -- so the later midpoints are far apart
  let δ : ℝ := ((b : ℝ) - a) / 4
  have hδ : 0 < δ := by have : (a : ℝ) < b := hab.2.2.1; simp only [δ]; linarith
  have hfar : ∀ n, ∀ x ∈ stage F y (m + n), δ ≤ dist (y (m + n + 1)) x := fun n x hx => by
    have hg := hgap (m + n)
    have h1 := hlong (m + n) a b (hstay n)
    have h2 := hmid (m + n + 1)
    rw [Subtype.dist_eq, Real.dist_eq]
    have h3 : x ≤ l (m + n + 1) ∨ r (m + n + 1) ≤ x := by
      by_contra h4; push Not at h4; exact hg.2.2.2 x hx h4
    rcases h3 with h3 | h3
    · have h3' : (x : ℝ) ≤ l (m + n + 1) := h3
      refine le_trans ?_ (le_abs_self _); simp only [δ]; linarith
    · have h3' : (r (m + n + 1) : ℝ) ≤ x := h3
      refine le_trans ?_ (neg_le_abs _); simp only [δ]; linarith
  obtain ⟨p, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun n => y (m + n + 1)) fun _ => mem_univ _
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq δ hδ
  have h1 := hN (N + 1) (by omega)
  have h2 : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  have h3 := hfar (φ (N + 1)) (y (m + φ N + 1)) (Or.inr ⟨m + φ N + 1, by omega, by omega, rfl⟩)
  exact absurd h1 (not_lt.2 h3)

/-- A closed embedding of `Ω` onto a set that contains the two endpoints. -/
lemma exists_scaled_embedding : ∃ ι : Omega → I, Continuous ι ∧ Function.Injective ι ∧ 0 ∈ range ι ∧ 1 ∈ range ι := by
  obtain ⟨χ, hχ⟩ := exists_cantor_embedding
  let κ : Omega → ℝ := fun u => (cantorSetHomeomorphNatToBool.symm (χ u) : ℝ)
  have hc : Continuous κ := continuous_subtype_val.comp (cantorSetHomeomorphNatToBool.symm.continuous.comp hχ.continuous)
  have hi : Function.Injective κ := Subtype.val_injective.comp (cantorSetHomeomorphNatToBool.symm.injective.comp hχ.injective)
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hp' : ∀ u, κ p ≤ κ u := fun u => hp (mem_univ u)
  have hq' : ∀ u, κ u ≤ κ q := fun u => hq (mem_univ u)
  have hne : (pt .empty trivial : Omega) ≠ pt (.leaf true 1) trivial := fun h => by
    have h1 := congrFun (congrArg Subtype.val h) 1
    change Tree.empty.code 1 = (Tree.leaf true 1).code 1 at h1
    simp [Tree.code] at h1
  have hlt : κ p < κ q := by
    refine lt_of_le_of_ne (hp' q) fun h => hne (hi ?_)
    exact (le_antisymm ((hq' _).trans (h ▸ hp' _)) ((hq' _).trans (h ▸ hp' _)))
  have hd : 0 < κ q - κ p := sub_pos.2 hlt
  have hm : ∀ u, (κ u - κ p) / (κ q - κ p) ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨div_nonneg (sub_nonneg.2 (hp' u)) hd.le, (div_le_one hd).2 (sub_le_sub_right (hq' u) _)⟩
  let ι : Omega → I := fun u => ⟨(κ u - κ p) / (κ q - κ p), hm u⟩
  refine ⟨ι, Continuous.subtype_mk ((hc.sub continuous_const).div_const _) hm, fun u v h => hi ?_, ⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · have h1 : (κ u - κ p) / (κ q - κ p) = (κ v - κ p) / (κ q - κ p) := congrArg Subtype.val h
    rw [div_left_inj' hd.ne'] at h1; linarith
  · exact Subtype.ext (by change (κ p - κ p) / _ = (0 : ℝ); simp)
  · exact Subtype.ext (by change (κ q - κ p) / _ = (1 : ℝ); exact div_self hd.ne')

theorem exists_bisection : ∃ (ι : Omega → I) (y l r : ℕ → I), IsBisection ι y l r := by
  obtain ⟨ι, hc, hi, h0, h1⟩ := exists_scaled_embedding
  let e : IEmb Omega := ⟨ι, hc, hi, h0, h1⟩
  have hne : range ι ≠ univ := fun h => by
    have hb : Function.Bijective ι := ⟨hi, range_eq_univ.1 h⟩
    let φ : Omega ≃ₜ I := (Equiv.ofBijective ι hb).toHomeomorphOfIsInducing (hc.isClosedEmbedding hi).isInducing
    have h2 : IsPreconnected (univ : Set Omega) := by
      rw [← φ.symm.surjective.range_eq]; exact isPreconnected_range φ.symm.continuous
    obtain ⟨p, hp⟩ := h0
    obtain ⟨q, hq⟩ := h1
    have h3 : p = q := h2.subsingleton (mem_univ p) (mem_univ q)
    rw [← h3, hp] at hq
    exact zero_ne_one hq
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨a, b, hab, -, -⟩ := (e.filled x).resolve_left hx
  obtain ⟨y, l, r, h2, h3, h4⟩ := exists_enumeration ⟨a, b, hab⟩
  exact ⟨ι, y, l, r, ⟨hc, hi, h0, h1, h2, h3, h4⟩⟩

end C01
