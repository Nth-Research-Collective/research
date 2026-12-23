import QueueError
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace FossHalfLoad

open Filter
open scoped ENNReal Topology

/-- Convergence for lists of one fixed length, in the maximum error. -/
def ListLimit (u : ℕ → List ℝ) (v : List ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, List.Forall₂ (fun x y => |x - y| ≤ e) (u n) v

theorem listLimit_unique {u : ℕ → List ℝ} {v w : List ℝ}
    (hv : ListLimit u v) (hw : ListLimit u w) : v = w := by
  obtain ⟨n, hn, hn'⟩ := ((hv 1 zero_lt_one).and (hw 1 zero_lt_one)).exists
  have hlen : v.length = w.length := hn.length_eq.symm.trans hn'.length_eq
  apply List.ext_get_iff.mpr
  refine ⟨hlen, ?_⟩
  intro j hj hj'
  by_contra hne
  let d := |v.get ⟨j, hj⟩ - w.get ⟨j, hj'⟩|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm, hm'⟩ := ((hv (d / 3) (by linarith)).and (hw (d / 3) (by linarith))).exists
  have hjm : j < (u m).length := hm.length_eq.symm ▸ hj
  obtain ⟨ha, hb⟩ := abs_le.mp (hm.get hjm hj)
  obtain ⟨hc, hd'⟩ := abs_le.mp (hm'.get hjm hj')
  have hsmall : d ≤ 2 * (d / 3) := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

def HistoriesBounded (s : ℕ) (A B : ℤ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n x, x ∈ fromEmpty s n A B → x ≤ C

private noncomputable def historyCoord (s n : ℕ) (A B : ℤ → ℝ) (i : Fin s) : ℝ :=
  (fromEmpty s n A B).get ⟨i, by rw [fromEmpty_length]; exact i.isLt⟩

noncomputable def emptyLimit (s : ℕ) (A B : ℤ → ℝ) : List ℝ :=
  List.ofFn fun i : Fin s => ⨆ n : ℕ, historyCoord s n A B i

theorem emptyLimit_convergence (s : ℕ) (A B : ℤ → ℝ) (hb : HistoriesBounded s A B) :
    ListLimit (fun n => fromEmpty s n A B) (emptyLimit s A B) := by
  obtain ⟨C, hC⟩ := hb
  intro e he
  have hcoord : ∀ i : Fin s, ∀ᶠ n : ℕ in atTop,
      dist (historyCoord s n A B i) (⨆ m : ℕ, historyCoord s m A B i) < e := by
    intro i
    have hm : Monotone (fun n => historyCoord s n A B i) := by
      apply monotone_nat_of_le_succ
      intro n
      exact (fromEmpty_succ_mono s n A B).get
        (by rw [fromEmpty_length]; exact i.isLt) (by rw [fromEmpty_length]; exact i.isLt)
    have hbound : BddAbove (Set.range fun n => historyCoord s n A B i) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hC n _ (List.get_mem _ _)
    exact Metric.tendsto_nhds.mp (tendsto_atTop_ciSup hm hbound) e he
  filter_upwards [Filter.eventually_all.mpr hcoord] with n hn
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [fromEmpty_length, emptyLimit], ?_⟩
  intro j hj hj'
  have hi := hn (⟨j, by rwa [fromEmpty_length] at hj⟩ : Fin s)
  rw [Real.dist_eq] at hi
  simpa [historyCoord, emptyLimit, List.get_ofFn] using hi.le

theorem listLimit_succ {u : ℕ → List ℝ} {v : List ℝ} (h : ListLimit u v) :
    ListLimit (fun n => u (n + 1)) v := by
  intro e he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h e he)
  exact eventually_atTop.mpr ⟨N, fun n hn => hN (n + 1) (by omega)⟩

theorem listLimit_step {u : ℕ → List ℝ} {v : List ℝ} (b a : ℝ) (h : ListLimit u v) :
    ListLimit (fun n => queueStep b a (u n)) (queueStep b a v) := by
  intro e he
  filter_upwards [h e he] with n hn
  exact queueStep_abs_bound b a e he.le hn

/-- If both histories are bounded, the empty-past limits obey the same
    arrival recursion as the finite histories. -/
theorem emptyLimit_shift (s : ℕ) (A B : ℤ → ℝ)
    (h : HistoriesBounded s A B)
    (hp : HistoriesBounded s (fun i => A (i - 1)) (fun i => B (i - 1))) :
    emptyLimit s A B =
      queueStep (B (-1)) (A (-1))
        (emptyLimit s (fun i => A (i - 1)) (fun i => B (i - 1))) := by
  apply listLimit_unique (listLimit_succ (emptyLimit_convergence s A B h))
  have ht := listLimit_step (B (-1)) (A (-1)) (emptyLimit_convergence s _ _ hp)
  simpa only [← fromEmpty_succ_shift s _ A B] using ht

theorem listLimit_head {u : ℕ → List ℝ} {v : List ℝ} (h : ListLimit u v) :
    Tendsto (fun n => (u n).headD 0) atTop (𝓝 (v.headD 0)) := by
  have head_bound (e : ℝ) (he : 0 ≤ e) {xs ys : List ℝ}
      (hr : List.Forall₂ (fun x y => |x - y| ≤ e) xs ys) :
      dist (xs.headD 0) (ys.headD 0) ≤ e := by
    cases hr with
    | nil => simpa using he
    | cons hxy _ => simpa [Real.dist_eq] using hxy
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [h (e / 2) (by linarith)] with n hn
  exact (head_bound _ (by linarith) hn).trans_lt (by linarith)

theorem wait_eq_emptyLimit_head {Ω : Type*} (s : ℕ) (A B : ℤ → Ω → ℝ) (ω : Ω)
    (h : HistoriesBounded s (fun i => A i ω) (fun i => B i ω)) :
    wait s A B ω = ENNReal.ofReal ((emptyLimit s (fun i => A i ω) (fun i => B i ω)).headD 0) := by
  have ht := listLimit_head (emptyLimit_convergence s _ _ h)
  have h₁ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have h₂ := tendsto_atTop_iSup (ENNReal.ofReal_mono.comp (fromEmpty_wait_mono s
    (fun i => A i ω) (fun i => B i ω)))
  exact tendsto_nhds_unique h₂ h₁

#print axioms emptyLimit_convergence
#print axioms emptyLimit_shift
#print axioms wait_eq_emptyLimit_head

end FossHalfLoad
