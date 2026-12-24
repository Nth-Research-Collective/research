import LeeYang.Challenge
import LeeYang.HeatThm
import LeeYang.GraceThm
import LeeYang.PolyThm
import LeeYang.MainThm
import LeeYang.Phi4
import LeeYang.Cor14
import LeeYang.Cor15a
import LeeYang.Cor15b
import LeeYang.Cor15c
import LeeYang.Pressure
import LeeYang.LemFlow
import LeeYang.LemLap
import LeeYang.LemTube
import LeeYang.Lorentz
import LeeYang.PNSpace
import LeeYang.Rem71
import LeeYang.Rem72
import LeeYang.Rem73

/-! Proofs of the statements of `LeeYang/Challenge.lean`. -/

open MvPolynomial MeasureTheory Filter Topology

namespace Solution

universe u

theorem thm_1_1_a : Challenge.Thm_1_1_a.{u} := fun _ _ _ _ J _ hJ h hh => LeeYang.main_ne_zero J hJ h hh

theorem thm_1_1_b : Challenge.Thm_1_1_b.{u} := fun _ _ _ _ J _ hJ c hc e he z hz =>
  LeeYang.main_zeros J hJ c hc e he z hz

theorem thm_1_2_a : Challenge.Thm_1_2_a.{u} := fun _ _ _ _ J _ hJ K _ hK h hh =>
  LeeYang.aniso_ne_zero J hJ K hK h hh

theorem thm_1_2_b : Challenge.Thm_1_2_b.{u} := fun _ _ _ _ J _ hJ K _ hK c hc z hz =>
  LeeYang.aniso_zeros J hJ K hK c hc z hz

theorem diag_norm {m : ℕ} (J : Fin (m + 2) → ℝ) (hJ : ∀ i : Fin (m + 1), |J i.succ| ≤ J 0) (u : Fin (m + 1) → ℝ) :
    ∑ i, ((Matrix.diagonal fun i : Fin (m + 1) => J i.succ).mulVec u) i ^ 2 ≤ J 0 ^ 2 * ∑ i, u i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hJ i) 2

theorem diag_aform {m : ℕ} (J : Fin (m + 2) → ℝ) (s s' : Fin (m + 2) → ℂ) :
    LeeYang.aform (J 0) (Matrix.diagonal fun i : Fin (m + 1) => J i.succ) s s' = ∑ i, (J i : ℂ) * (s i * s' i) := by
  rw [Fin.sum_univ_succ]
  unfold LeeYang.aform
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]; ring
  · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj.symm]; simp
  · simp

theorem thm_1_2_c : Challenge.Thm_1_2_c.{u} := by
  intro m V _ _ J _ hJ
  have h0 : ∀ x y, 0 ≤ J x y 0 := fun x y => (abs_nonneg _).trans (hJ x y 0)
  constructor
  · intro h hh
    have h1 := LeeYang.aniso_ne_zero (fun x y => J x y 0) h0
      (fun x y => Matrix.diagonal fun i : Fin (m + 1) => J x y i.succ) (fun x y u => diag_norm (J x y) (hJ x y) u) h hh
    unfold LeeYang.Zan at h1
    simp only [diag_aform] at h1
    exact h1
  · intro c hc z hz
    refine LeeYang.aniso_zeros (fun x y => J x y 0) h0
      (fun x y => Matrix.diagonal fun i : Fin (m + 1) => J x y i.succ) (fun x y u => diag_norm (J x y) (hJ x y) u) c hc z ?_
    unfold LeeYang.Zan
    simp only [diag_aform]
    refine Eq.trans ?_ hz
    congr 1; funext s; congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [LeeYang.dot, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

theorem thm_1_3 : Challenge.Thm_1_3.{u} := fun _ _ _ _ J _ hJ lam b hlam h hh =>
  LeeYang.phi4_ne_zero J hJ lam b hlam h hh

theorem cor_1_4_a : Challenge.Cor_1_4_a.{u} := by
  intro m V _ _ J _ hJ
  refine ⟨LeeYang.mag_div_antitone J hJ, fun t ht => ⟨LeeYang.mag_diff J hJ t, ?_, LeeYang.chi_perp_eq J ht⟩⟩
  exact (LeeYang.chi_par_le J hJ ht).trans (LeeYang.chi_perp_eq J ht).ge

theorem cor_1_4_b : Challenge.Cor_1_4_b.{u} := fun _ _ _ _ J _ hJ c hc n hn =>
  ⟨LeeYang.cumulant_sign J hJ c hc hn, LeeYang.moment_bound J hJ c hc n⟩

theorem cor_1_4_c : Challenge.Cor_1_4_c := by
  intro m ν J hJs hJ hsum
  obtain ⟨h1, p, hp, hlim, q, hq, hqlim⟩ := LeeYang.pressure m ν J hJ hJs hsum
  refine ⟨LeeYang.LA m J, p, fun Λ => ⟨(h1 Λ).1, (h1 Λ).2.1, fun e he => ?_⟩, hp,
    fun l a N hN => hlim l a N hN, q, hq, fun l a N hN e he => ?_⟩
  · have h2 := (h1 Λ).2.2 (WithLp.toLp 2 e) he
    have h3 : (LeeYang.LA m J Λ fun j => ((e j : ℝ) : ℂ)) = _ := h2
    rw [h3, Complex.ofReal_im]
  · refine (hqlim l a N hN e he).congr fun n => ?_
    have h2 : (Challenge.ZL J (Challenge.lbox (a n) (N n)) fun j => ((e j : ℝ) : ℂ)) =
        ((LeeYang.Zr (LeeYang.JA J (LeeYang.lbox (a n) (N n))) fun _ j => e j : ℝ) : ℂ) :=
      LeeYang.Zrot_real (LeeYang.JA J (LeeYang.lbox (a n) (N n))) fun _ j => e j
    rw [h2, Complex.ofReal_re]; rfl

theorem dlogZ_eq {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ)
    (x : V) (i : Fin (m + 2)) : Challenge.dlogZ J h x i = LeeYang.mvec J h x i := LeeYang.mvec_grad J h x i

theorem cor_1_5_a : Challenge.Cor_1_5_a.{u} := by
  intro m V _ _ J _ hJ h hh x
  have h1 : Challenge.dlogZ J h x = LeeYang.mvec J h x := funext fun i => dlogZ_eq J h x i
  rw [h1]; exact LeeYang.mag_closure J hJ h hh x

theorem cor_1_5_b : Challenge.Cor_1_5_b.{u} := fun _ _ _ _ J _ hJ h e he h0 x y a b ha hb =>
  LeeYang.trunc_le J hJ h e he h0 x y a b ha hb

theorem cor_1_5_c : Challenge.Cor_1_5_c.{u} := by
  intro m K C hC hCU
  obtain ⟨A, μ, hA, hμ, H⟩ := LeeYang.mass_gap.{u} m K hC hCU
  refine ⟨A, μ, hA, hμ, fun V _ _ J hJs hJ hK z hz x y i j n hn => ?_⟩
  have h1 := H V J hJ hJs hK z hz x y i j n hn
  have h2 : Challenge.ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j =
      LeeYang.hess J (LeeYang.unifC m V z) x i y j := by
    unfold Challenge.ddlogZ LeeYang.hess
    congr 1; funext t; exact dlogZ_eq J _ x i
  rw [h2]; exact h1

theorem thm_3_1 : Challenge.Thm_3_1 := fun _ _ _ hP hz t ht q hq => LeeYang.heat_flow hP hz t ht q hq

theorem thm_4_1 : Challenge.Thm_4_1 := fun _ _ _ hP hz => LeeYang.grace hP hz

theorem aform_one {m : ℕ} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s s' : Fin (m + 2) → ℂ) :
    LeeYang.aform 1 R s s' = LeeYang.bform R s s' := by
  rw [LeeYang.bform_eq]; unfold LeeYang.aform; rw [Complex.ofReal_one, one_mul]

theorem thm_5_1 : Challenge.Thm_5_1.{u} := by
  intro m V _ _ B S _ _ a b ε h0 h1 R hR k x v hv l ζ hζ
  have h := LeeYang.poly_ne_zero a b ε h0 h1 R hR k x v hv l ζ hζ
  simp only [← aform_one] at h
  exact h

theorem cor_5_2 : Challenge.Cor_5_2.{u} := fun _ _ _ _ _ _ a b ε h0 h1 k c hc l z hz =>
  LeeYang.finite_zeros a b ε h0 h1 k c hc l z hz

theorem answer : Challenge.theoremStatements.{u} :=
  ⟨thm_1_1_a, thm_1_1_b, thm_1_2_a, thm_1_2_b, thm_1_2_c, thm_1_3, cor_1_4_a, cor_1_4_b, cor_1_4_c, cor_1_5_a,
    cor_1_5_b, cor_1_5_c, thm_3_1, thm_4_1, thm_5_1, cor_5_2⟩

theorem lemmas : Challenge.lemmaStatements :=
  ⟨LeeYang.lem_2_1, LeeYang.lem_2_2, LeeYang.lem_2_3, LeeYang.lem_2_4, LeeYang.lem_2_5, LeeYang.generator,
    LeeYang.lem_3_2, LeeYang.lem_3_3, LeeYang.lem_3_4, LeeYang.lem_3_5⟩

theorem cor_1_5_c_dist : Challenge.Cor_1_5_c_dist.{u} := by
  intro m K C hC hCU
  obtain ⟨A, μ, hA, hμ, H⟩ := cor_1_5_c.{u} m K C hC hCU
  refine ⟨A, μ, hA, hμ, fun V _ _ J hJs hJ hK z hz x y i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact H V J hJs hJ hK z hz x y i j _ h.coe_dist_eq_edist.le
  · have h1 : ∀ n : ℕ, _ ≤ A * Real.exp (-μ * n) := fun n =>
      H V J hJs hJ hK z hz x y i j n (by rw [SimpleGraph.edist_eq_top_of_not_reachable h]; exact le_top)
    have h2 : Tendsto (fun n : ℕ => A * Real.exp (-μ * n)) atTop (𝓝 0) := by
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hμ)
      simpa [Function.comp_def] using h3.const_mul A
    exact norm_le_zero_iff.1 (ge_of_tendsto' h2 h1)

theorem remarks : Challenge.remarkStatements.{u} :=
  ⟨cor_1_5_c_dist, LeeYang.rem_7_1_three, LeeYang.rem_7_1_two, LeeYang.rem_7_2, LeeYang.rem_7_3⟩

end Solution
