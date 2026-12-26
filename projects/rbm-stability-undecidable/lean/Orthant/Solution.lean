import Orthant.Comp
import Orthant.UniD
import Orthant.Noise

/-! # Proof of Theorems 1.1 and 1.2 -/

namespace Orthant
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The coordinates of the network. -/
abbrev Co := Crd (Gate USt UBr URg)

set_option maxRecDepth 100000 in
theorem card_co : Fintype.card Co = 1040 := by decide +kernel

variable {d : ℕ}

theorem exists_eqv (hd : 1040 ≤ d) : Nonempty (Fin d ≃ Co ⊕ Fin (d - 1040)) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_sum, card_co, Fintype.card_fin, Fintype.card_fin]; omega)⟩

variable {p : ℕ} (e : Fin d ≃ Co ⊕ Fin p)

/-! ## The computable map -/

theorem CQ.cast_mem {f : TM → ℝ} (h : CQ f) (T : TM) : f T ∈ (Rat.castHom ℝ).fieldRange := by
  obtain ⟨g, -, h⟩ := h; exact ⟨(g T).val, h T⟩

theorem exists_list : ∃ L : TM → List QCode, Primrec L ∧ ∀ T, thetaOf d (L T) = padθ e ∧ matOf d (L T) = padR e T.net := by
  have hθ : ∀ i, CQ fun _ => padθ e i := fun i => by
    unfold padθ
    cases e i with
    | inl a => cases a <;> simp only [Sum.elim_inl, Net.drift] <;> cq
    | inr a => simp only [Sum.elim_inr]; exact CQ.one.neg
  have hR : ∀ i j, CQ fun T => padR e T.net i j := fun i j => by
    unfold padR
    cases e i with
    | inl a =>
      cases e j with
      | inl b => exact CQ.mat a b
      | inr b => exact CQ.zero
    | inr a =>
      cases e j with
      | inl b => exact CQ.zero
      | inr b =>
        change CQ fun _ => (1 : Matrix (Fin p) (Fin p) ℝ) a b
        simp only [Matrix.one_apply]; exact CQ.ite _ CQ.one CQ.zero
  choose gθ pθ vθ using hθ
  choose gR pR vR using hR
  refine ⟨fun T => List.ofFn fun k : Fin (d + d * d) => if h : (k : ℕ) < d then gθ ⟨k, h⟩ T else
      gR ⟨(k - d) / d, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨(k - d) % d, Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · have := k.2; subst h0; simp at this
        · exact h0)⟩ T, Primrec.list_ofFn fun k => ?_, fun T => ⟨funext fun i => ?_, funext fun i => funext fun j => ?_⟩⟩
  · split_ifs
    exacts [pθ _, pR _ _]
  · unfold thetaOf
    have h : (i : ℕ) < d + d * d := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h]
    simp only [i.2, dif_pos, Option.getD_some]; exact vθ i T
  · unfold matOf
    have h1 : d * (i : ℕ) + j < d * d := by
      have := i.2; have := j.2
      calc d * (i : ℕ) + j < d * i + d := by omega
        _ = d * (i + 1) := by ring
        _ ≤ d * d := Nat.mul_le_mul_left _ i.2
    have h : d + d * (i : ℕ) + j < d + d * d := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h]
    have h2 : ¬ d + d * (i : ℕ) + j < d := by omega
    have h3 : d + d * (i : ℕ) + j - d = d * i + j := by omega
    have h4 : (d * (i : ℕ) + j) / d = i := by
      rw [Nat.mul_add_div (by have := i.2; omega), Nat.div_eq_of_lt j.2, add_zero]
    have h5 : (d * (i : ℕ) + j) % d = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    simp only [h2, dif_neg, not_false_eq_true, Option.getD_some, h3, h4, h5]
    exact vR i j T

/-! ## The two cases -/

section cases
variable {T : TM} (ok : T.Ok)
include ok

theorem am_fits : Fits T.am T.A T.th := by
  refine uni_fits ok.sy2 ok.st2 T.tab ?_
  have : (1 : ℝ) ≤ 2 * bs T.sy := by have : (0 : ℝ) ≤ T.sy := Nat.cast_nonneg _
                                     unfold bs; linarith
  have := one_le_pow₀ (n := 4) this
  unfold TM.A; linarith

/-- If the machine is mortal, each fluid path is `0` after a time proportional to its starting point. -/
theorem halt_case (hm : T.Mortal) : ∃ K : ℝ, ∀ z Z Y, Fluid (padθ e) (padR e T.net) z Z Y → ∀ t : ℝ≥0, K * ‖z‖ ≤ t → Z t = 0 := by
  obtain ⟨n0, h0⟩ := uni_a ok hm
  have f := am_fits ok
  obtain ⟨K, K0, HK⟩ := fluid_stable f.good (f.mortal h0)
  refine ⟨K * Fintype.card Co + 1, fun z Z Y h t ht => ?_⟩
  have S := Reflects.sol h rfl
  have z0 : ∀ k, Z 0 k = z k := fun k => by
    have := congrFun (h.eq 0) k; rw [h.zero] at this; simpa using this
  have nz : ∀ k, z k ≤ ‖z‖ := fun k => (le_abs_self _).trans (norm_le_pi_norm z k)
  have zz : 0 ≤ ‖z‖ := norm_nonneg z
  have K1 : 0 ≤ K * Fintype.card Co * ‖z‖ := by positivity
  have T1 : tot (fun i t => Z t.toNNReal (e.symm (.inl i))) 0 ≤ Fintype.card Co * ‖z‖ := by
    unfold tot
    refine (Finset.sum_le_sum fun i _ => (by beta_reduce; rw [Real.toNNReal_zero, z0]; exact nz _ : _ ≤ ‖z‖)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have H := HK _ _ S t t.2 (by have := mul_le_mul_of_nonneg_left T1 K0; change _ ≤ (t : ℝ); linarith)
  funext k
  obtain ⟨x, rfl⟩ := e.symm.surjective k
  cases x with
  | inl i => have := H i; simpa only [Real.toNNReal_coe, Pi.zero_apply] using this
  | inr a => exact Reflects.extra h a (by have := nz (e.symm (.inr a)); linarith)

/-- If the machine has an infinite run from a finite configuration, paths from large multiples of a rational point escape. -/
theorem run_case (he : T.Escapes) : ∃ z : Fin d → ℚ, (∀ k, 0 ≤ z k) ∧ ∃ ϱ0 : ℝ, 1 ≤ ϱ0 ∧ ∀ ϱ, ϱ0 ≤ ϱ → ∀ B Z Y,
    Reflects (padθ e) (padR e T.net) (fun k => ϱ * z k) B Z Y → B 0 = 0 → (∀ (t : ℝ≥0) i, |B t i| ≤ (ϱ + t) ^ (3 / 4 : ℝ)) →
    (∀ t, 1 ≤ ‖Z t‖) ∧ Tendsto (fun t => ‖Z t‖) atTop atTop := by
  obtain ⟨β, u, C, I⟩ := uni_b ok he
  obtain ⟨W, W1, W2, W3⟩ := I.wt
  have f := am_fits ok
  have run : T.am.Esc T.A C (2 * bs T.sy) β u W :=
    ⟨I.C1, by have : (0 : ℝ) ≤ T.sy := Nat.cast_nonneg _
              unfold bs; linarith, rfl, I.nn, I.bx, I.st, I.up, W1, W2, W3⟩
  obtain ⟨ϱ0, h1, H⟩ := escape f run
  -- the starting point is rational and nonnegative
  let Q := (Rat.castHom ℝ).fieldRange
  have z00 : (0 : ℝ) ∈ Q ∧ (0 : ℝ) ≤ 0 := ⟨Q.zero_mem, le_rfl⟩
  have B0 := f.good.B0
  have tQ : ∀ j : Gate USt UBr URg, AM.start.tok (T.am.src (β 0)) (u 0) j ∈ Q ∧ 0 ≤ AM.start.tok (T.am.src (β 0)) (u 0) j := fun j => by
    cases j with
    | mem σ y =>
      cases y with
      | l => simp only [AM.start.tok]; split_ifs; exacts [⟨Q.one_mem, zero_le_one⟩, z00]
      | r i =>
        simp only [AM.start.tok]; split_ifs
        · obtain ⟨r, hr⟩ := I.rat i; exact ⟨⟨r, hr⟩, I.nn 0 i⟩
        · exact z00
      | e => exact z00
    | _ => exact z00
  have BQ : T.net.B ∈ Q := by
    have h := (CQ.mat .C0 .C1).cast_mem T
    have e1 : T.net.mat .C0 .C1 = 1 + T.net.B := by simp [Net.mat, Net.row]
    rw [e1] at h; simpa using Q.sub_mem h Q.one_mem
  have sQ : ∀ i, T.am.start T.A T.th (T.am.src (β 0)) (u 0) i ∈ Q ∧ 0 ≤ T.am.start T.A T.th (T.am.src (β 0)) (u 0) i := fun i => by
    cases i with
    | C1 => exact ⟨Q.div_mem Q.one_mem BQ, by simp only [AM.start]; exact div_nonneg zero_le_one B0.le⟩
    | s j => exact tQ j
    | z j => exact ⟨Q.sum_mem fun i _ => Q.mul_mem ((CQ.ww j i).cast_mem T) (tQ i).1,
        Finset.sum_nonneg fun i _ => mul_nonneg (f.good.w0 j i) (tQ i).2⟩
    | _ => exact z00
  have ex : ∀ k, ∃ r : ℚ, (r : ℝ) = Sum.elim (T.am.start T.A T.th (T.am.src (β 0)) (u 0)) (fun _ => 0) (e k) := fun k => by
    cases e k with
    | inl i => exact (sQ i).1
    | inr a => exact ⟨0, by simp⟩
  choose z hz using ex
  refine ⟨z, fun k => ?_, ϱ0, h1, fun ϱ hϱ B Z Y h hB hN => ?_⟩
  · have : (0 : ℝ) ≤ z k := by
      rw [hz]; cases e k with
      | inl i => exact (sQ i).2
      | inr a => exact le_rfl
    exact_mod_cast this
  · have S := h.sol hB
    have z0 : ∀ k, Z 0 k = ϱ * z k := fun k => by
      have := congrFun (h.eq 0) k; rw [hB, h.zero] at this; simpa using this
    obtain ⟨k1, k2⟩ := H ϱ hϱ _ _ _ S (fun i => by
        rw [Real.toNNReal_zero, z0, hz, Equiv.apply_symm_apply]; rfl) (fun i t ht => by
        have := hN t.toNNReal (e.symm (.inl i)); rwa [Real.coe_toNNReal t ht] at this)
    have n1 : ∀ (t : ℝ≥0) k, Z t k ≤ ‖Z t‖ := fun t k => (le_abs_self _).trans (norm_le_pi_norm (Z t) k)
    have n3 : ∀ {c : ℝ} (t : ℝ≥0), c ≤ Z (t : ℝ).toNNReal (e.symm (.inl .C0)) + Z (t : ℝ).toNNReal (e.symm (.inl .C1))
        + Z (t : ℝ).toNNReal (e.symm (.inl .C2)) → c ≤ 3 * ‖Z t‖ := fun t ht => by
      rw [Real.toNNReal_coe] at ht
      linarith [n1 t (e.symm (.inl .C0)), n1 t (e.symm (.inl .C1)), n1 t (e.symm (.inl .C2))]
    refine ⟨fun t => by have := n3 t (k1 t t.2); linarith, tendsto_atTop.2 fun R => ?_⟩
    obtain ⟨t0, ht0⟩ := k2 (3 * R)
    filter_upwards [eventually_ge_atTop t0.toNNReal] with t ht
    have := n3 t (ht0 t (Real.toNNReal_le_iff_le_coe.1 ht)); linarith

end cases

/-- A fluid path can be scaled. -/
theorem Reflects.scale {θ : Fin d → ℝ} {R : Matrix (Fin d) (Fin d) ℝ} {z : Fin d → ℝ} {Z Y : ℝ≥0 → Fin d → ℝ}
    (h : Reflects θ R z 0 Z Y) {ϱ : ℝ≥0} (h0 : 0 < ϱ) :
    Reflects θ R (fun k => (ϱ : ℝ) * z k) 0 (fun t => (ϱ : ℝ) • Z (t / ϱ)) (fun t => (ϱ : ℝ) • Y (t / ϱ)) := by
  have p : (0 : ℝ) < ϱ := h0
  have c : Continuous fun t : ℝ≥0 => t / ϱ := continuous_id.div_const ϱ
  refine ⟨fun t => ?_, fun t i => mul_nonneg p.le (h.nonneg _ _), (h.contZ.comp c).const_smul (ϱ : ℝ), (h.contY.comp c).const_smul (ϱ : ℝ),
    by simp [h.zero], fun s t hst i => mul_le_mul_of_nonneg_left (h.mono (div_le_div_of_nonneg_right hst h0.le) i) p.le, fun i s t hst H => ?_⟩
  · rw [h.eq (t / ϱ), Matrix.mulVec_smul]
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, NNReal.coe_div]; field_simp; ring
  · refine congrArg _ (h.flat i _ _ (div_le_div_of_nonneg_right hst h0.le) fun u h1 h2 => ?_)
    have := H (u * ϱ) (by rwa [div_le_iff₀ h0] at h1) (by rwa [le_div_iff₀ h0] at h2)
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ u h0.ne'] at this
    exact (mul_pos_iff_of_pos_left p).1 this

theorem Reflects.contB {θ : Fin d → ℝ} {R : Matrix (Fin d) (Fin d) ℝ} {z : Fin d → ℝ} {B Z Y : ℝ≥0 → Fin d → ℝ}
    (h : Reflects θ R z B Z Y) : Continuous B := by
  have : B = fun t : ℝ≥0 => Z t - z - (t : ℝ) • θ - R.mulVec (Y t) := funext fun t => by rw [h.eq t]; abel
  rw [this]
  exact ((h.contZ.sub continuous_const).sub (NNReal.continuous_coe.smul continuous_const)).sub (Continuous.matrix_mulVec continuous_const h.contY)

/-! ## The theorems -/

theorem reduction (bek : BernardElKharroubi) (bk : BaeumerKresin) (hd : 1040 ≤ d) : Reduction d := by
  obtain ⟨M, hM, HM⟩ := bk
  obtain ⟨e⟩ := exists_eqv hd
  obtain ⟨L, pL, hL⟩ := exists_list e
  refine ⟨fun c => L (M c), pL.to_comp.comp hM, fun c => ?_⟩
  obtain ⟨ok, h1, h2⟩ := HM c
  simp only [(hL (M c)).1, (hL (M c)).2]
  have adm := pad_adm e _ (am_fits ok).good
  refine ⟨adm, fun hc => halt_case e ok (h1 hc), fun hc => ?_⟩
  obtain ⟨z, z0, ϱ0, hϱ0, H⟩ := run_case e ok (h2 hc)
  have z0' : ∀ k, (0 : ℝ) ≤ z k := fun k => by exact_mod_cast z0 k
  refine ⟨z, bek d _ _ adm _ z0', fun Z Y h => ?_, fun Γ hΓ => ?_⟩
  · lift ϱ0 to ℝ≥0 using by linarith
    have p : (0 : ℝ) < ϱ0 := by linarith
    have p' : 0 < ϱ0 := p
    obtain ⟨-, h3⟩ := H ϱ0 le_rfl _ _ _ (h.scale p') rfl fun t i => by
      simp only [Pi.zero_apply, abs_zero]; positivity
    have h5 := (h3.comp (tendsto_id.atTop_mul_const p')).atTop_div_const p
    refine h5.congr fun t => ?_
    simp only [Function.comp, id, mul_div_cancel_right₀ t p'.ne', norm_smul, Real.norm_of_nonneg p.le]
    field_simp
  · obtain ⟨ϱ1, hϱ1, HN⟩ := noise Γ fun i => (hΓ.diag_pos (i := i)).le
    refine ⟨max ϱ0 ϱ1, lt_max_of_lt_right hϱ1, fun Ω mΩ P hP ℱ B Z Y S => ?_⟩
    obtain ⟨E, hE, PE, hN⟩ := HN _ (le_max_right ϱ0 ϱ1) Ω mΩ P hP ℱ B S.bm
    obtain ⟨F, hF, mF, PF⟩ := exists_measurable_superset_of_null (S.bm.zero.and S.path)
    refine ⟨E \ F, hE.diff mF, ?_, fun ω hω => ?_⟩
    · rw [measure_sdiff_null PF]; exact lt_of_lt_of_le (by simp) PE
    · have hg := not_not.1 fun hn => hω.2 (hF hn)
      exact H _ (le_max_left _ _) _ _ _ hg.2 hg.1 (hN ω hω.1 hg.2.contB)

/-- A partial algorithm that is right on the image of a computable map decides the halting problem. -/
theorem no_alg {Q : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → Prop} {D : Nat.Partrec.Code → List QCode} (hD : Computable D)
    (adm : ∀ c, Adm (matOf d (D c))) (h : ∀ c, Q (thetaOf d (D c)) (matOf d (D c)) ↔ Halts c) : ¬ ∃ f, Decides d Q f := by
  rintro ⟨f, hf, H⟩
  classical
  refine ComputablePred.halting_problem 0 ⟨inferInstance, ?_⟩
  refine (hf.comp hD).of_eq fun c => ?_
  obtain ⟨b, hb, e⟩ := H _ (adm c)
  have : b = decide (c.eval 0).Dom := by
    rw [h c] at e; unfold Halts at e
    cases b <;> simp_all
  rw [Part.eq_some_iff.2 hb, this]; rfl

/-- An algorithm for a given starting point would enumerate the programs that do not halt: it tries all starting points. -/
theorem no_alg_from {D : Nat.Partrec.Code → List QCode} (hD : Computable D) (adm : ∀ c, Adm (matOf d (D c)))
    (h1 : ∀ c, Halts c → Stable (thetaOf d (D c)) (matOf d (D c)))
    (h2 : ∀ c, ¬ Halts c → ∃ z : Fin d → ℚ, (∀ i, 0 ≤ z i) ∧ ¬ StableFrom (thetaOf d (D c)) (matOf d (D c)) fun i => z i) :
    ¬ ∃ f, DecidesFrom d f := by
  rintro ⟨f, hf, H⟩
  -- the code `|x|` of a starting point: every entry `(a, b, c)` is replaced by `(a, 0, c)`
  let N : List QCode → List QCode := fun l => l.map fun x => (x.1, 0, x.2.2)
  have pN : Primrec N := Primrec.list_map .id
    ((Primrec.fst.comp .snd).pair ((Primrec.const 0).pair (Primrec.snd.comp (Primrec.snd.comp .snd))))
  have N0 : ∀ l i, 0 ≤ thetaOf d (N l) i := fun l i => by
    have : ∀ x : QCode, 0 ≤ QCode.val (x.1, 0, x.2.2) := fun x => by
      unfold QCode.val; simp only [Nat.cast_zero, sub_zero]; positivity
    unfold thetaOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[(i : ℕ)]? with
    | none => simp [QCode.val]
    | some x => exact_mod_cast this x
  have N1 : ∀ z : Fin d → ℚ, (∀ i, 0 ≤ z i) → ∃ l, thetaOf d (N l) = fun i => (z i : ℝ) := fun z hz =>
    ⟨List.ofFn fun i => ((z i).num.toNat, 0, (z i).den - 1), funext fun i => by
      unfold thetaOf
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, dif_pos i.2]
      simp only [Option.map_some, Option.getD_some, QCode.val]
      have a : (((z i).num.toNat : ℕ) : ℚ) = (z i).num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (hz i))
      have b : (((z i).den - 1 : ℕ) : ℚ) + 1 = (z i).den := by exact_mod_cast Nat.succ_pred_eq_of_pos (z i).pos
      rw [a, b]; simp [Rat.num_div_den]⟩
  let g : Nat.Partrec.Code → ℕ →. Bool := fun c n => (f (D c, N ((Encodable.decode n).getD []))).map not
  have hg : Partrec₂ g := by
    refine Partrec.map (hf.comp ((hD.comp .fst).pair (pN.to_comp.comp ?_))) (Primrec.not.to_comp.comp .snd).to₂
    exact (Primrec.option_getD.comp (Primrec.decode.comp .snd) (Primrec.const [])).to_comp
  refine ComputablePred.halting_problem_not_re 0 ((Partrec.dom_re (Partrec.rfind hg)).of_eq fun c => ?_)
  have key : ∀ n, ∃ b ∈ f (D c, N ((Encodable.decode n).getD [])), b = true ↔
      StableFrom (thetaOf d (D c)) (matOf d (D c)) (thetaOf d (N ((Encodable.decode n).getD []))) := fun n =>
    H _ _ (adm c) (N0 _)
  rw [Nat.rfind_dom']
  constructor
  · rintro ⟨n, hn, -⟩ hc
    obtain ⟨b, hb, e⟩ := key n
    have : b = true := e.2 (h1 c hc _)
    obtain ⟨b', hb', e'⟩ := (Part.mem_map_iff _).1 hn
    rw [Part.mem_unique hb' hb, this] at e'; simp at e'
  · intro hc
    obtain ⟨z, z0, hz⟩ := h2 c hc
    obtain ⟨l, hl⟩ := N1 z z0
    refine ⟨Encodable.encode l, ?_, fun {m} _ => ?_⟩
    · obtain ⟨b, hb, e⟩ := key (Encodable.encode l)
      simp only [Encodable.encodek, Option.getD_some, hl] at hb e
      have : b = false := by simpa using fun hb' => hz (e.1 hb')
      refine (Part.mem_map_iff _).2 ⟨b, ?_, by simp [this]⟩
      simpa only [Encodable.encodek, Option.getD_some] using hb
    · obtain ⟨b, hb, -⟩ := key m
      exact Part.dom_iff_mem.2 ⟨_, Part.mem_map _ hb⟩

theorem main (bek : BernardElKharroubi) (tw : TaylorWilliams) (dw : DupuisWilliams) (bk : BaeumerKresin) (hd : 1040 ≤ d) : Main d := by
  obtain ⟨D, hD, H⟩ := reduction bek bk hd
  have st : ∀ c, Stable (thetaOf d (D c)) (matOf d (D c)) ↔ Halts c := fun c => by
    obtain ⟨-, h1, h2⟩ := H c
    refine ⟨fun hs => ?_, fun hc z Z Y h => ?_⟩
    · by_contra hc
      obtain ⟨z, ⟨Z, Y, h⟩, h3, -⟩ := h2 hc
      exact not_tendsto_nhds_of_tendsto_atTop (h3 Z Y h) _ (hs _ Z Y h).norm
    · obtain ⟨K, HK⟩ := h1 hc
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (K * ‖z‖).toNNReal] with t ht
      exact (HK z Z Y h t (Real.toNNReal_le_iff_le_coe.1 ht)).symm
  have z0 : ∀ {c} {z : Fin d → ℚ} {Z Y}, Fluid (thetaOf d (D c)) (matOf d (D c)) (fun i => z i) Z Y → ∀ k, (0 : ℝ) ≤ z k := fun {c z Z Y} h k => by
    have := congrFun (h.eq 0) k; rw [h.zero] at this
    have e : Z 0 k = z k := by simpa using this
    rw [← e]; exact h.nonneg _ _
  refine ⟨no_alg hD (fun c => (H c).1) st, ?_, no_alg_from hD (fun c => (H c).1) (fun c => (st c).2) fun c hc => ?_⟩
  swap
  · obtain ⟨z, ⟨Z, Y, h⟩, h3, -⟩ := (H c).2.2 hc
    exact ⟨z, fun i => by exact_mod_cast z0 h i, fun hs =>
      not_tendsto_nhds_of_tendsto_atTop (h3 Z Y h) _ (hs Z Y h).norm⟩
  refine fun Γ hΓ => no_alg hD (fun c => (H c).1) fun c => ⟨fun hs => ?_, fun hc =>
    dw d _ Γ _ (H c).1 hΓ ((st c).2 hc)⟩
  by_contra hc
  obtain ⟨z, ⟨Z0, Y0, h0⟩, -, h3⟩ := (H c).2.2 hc
  obtain ⟨ϱ, hϱ, h4⟩ := h3 Γ hΓ
  obtain ⟨Ω, mΩ, P, hP, ℱ, B, Z, Y, S⟩ := tw d (thetaOf d (D c)) Γ (matOf d (D c)) (H c).1 hΓ (fun k => ϱ * z k) fun k => mul_nonneg hϱ.le (z0 h0 k)
  obtain ⟨E, hE, PE, h5⟩ := h4 Ω mΩ P hP ℱ B Z Y S
  have fin := hs Ω mΩ P hP ℱ _ B Z Y S (Metric.ball 0 1) Metric.isOpen_ball (Metric.mem_ball_self one_pos)
  refine fin.ne (top_le_iff.1 ?_)
  calc (⊤ : ℝ≥0∞) = ⊤ * P E := (ENNReal.top_mul PE.ne').symm
    _ = ∫⁻ _ in E, ⊤ ∂P := by rw [setLIntegral_const]
    _ ≤ ∫⁻ ω in E, hit (fun t => Z t ω) (Metric.ball 0 1) ∂P := by
        refine setLIntegral_mono' hE fun ω hω => ?_
        unfold hit
        refine le_iInf fun t => le_iInf fun ht => ?_
        have := (h5 ω hω).1 t
        rw [mem_ball_zero_iff] at ht; linarith
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The full claim, with the four theorems from the literature as hypotheses. -/
theorem answer : Frozen := fun bek tw dw bk _ hd => ⟨main bek tw dw bk hd, reduction bek bk hd⟩

end Orthant
