import Orthant.Challenge
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! # A mortal Turing machine halts within a fixed number of steps -/

namespace Orthant
open Set

namespace TM
variable {T : TM}

theorem Step.isCfg (ok : T.Ok) {c c' : ℕ × (ℤ → ℕ)} (h : T.Step c c') (hc : T.IsCfg c) : T.IsCfg c' := by
  obtain ⟨q, a, μ, h1, h2, h3⟩ := h
  have := ok.ent_lt _ _ _ _ h1
  refine ⟨h2 ▸ this.1, fun k => ?_⟩
  rw [h3, Function.update_apply]; split_ifs
  exacts [this.2, hc.2 _]

/-- A run of `n` steps from `c`. -/
def Runs (T : TM) : ℕ → ℕ × (ℤ → ℕ) → Prop
  | 0, _ => True
  | n + 1, c => ∃ c', T.Step c c' ∧ T.Runs n c'

theorem Step.det {c c' c'' : ℕ × (ℤ → ℕ)} (h : T.Step c c') (h' : T.Step c c'') : c' = c'' := by
  obtain ⟨q, a, μ, h1, h2, h3⟩ := h
  obtain ⟨q', a', μ', h1', h2', h3'⟩ := h'
  rw [h1] at h1'
  obtain ⟨rfl, rfl, rfl⟩ : q = q' ∧ a = a' ∧ μ = μ' := by simpa using h1'
  exact Prod.ext (h2.trans h2'.symm) (funext fun k => (h3 k).trans (h3' k).symm)

theorem Runs.pred {n : ℕ} : ∀ {c}, T.Runs (n + 1) c → T.Runs n c := by
  induction n with
  | zero => intro c _; trivial
  | succ n ih => intro c ⟨c', h1, h2⟩; exact ⟨c', h1, ih h2⟩
theorem Runs.mono {n k : ℕ} (hk : k ≤ n) {c} (h : T.Runs n c) : T.Runs k c := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- A run of `n` steps sees only cells in `[-n, n]`. -/
theorem Runs.local {n : ℕ} : ∀ {c d : ℕ × (ℤ → ℕ)}, T.Runs n c → c.1 = d.1 →
    (∀ k : ℤ, -n ≤ k → k ≤ n → c.2 k = d.2 k) → T.Runs n d := by
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro c d ⟨c', ⟨q, a, μ, h1, h2, h3⟩, hr⟩ e1 e2
    refine ⟨(q, fun k => Function.update d.2 0 a (k + ((μ : ℕ) - 1))), ⟨q, a, μ, ?_, rfl, fun _ => rfl⟩,
      ih hr h2 fun k k1 k2 => ?_⟩
    · rw [← e1, ← e2 0 (by omega) (by omega)]; exact h1
    · rw [h3]
      have := μ.2
      simp only [Function.update_apply]
      split_ifs
      · rfl
      · refine e2 _ ?_ ?_ <;> push_cast <;> omega

/-- A mortal machine halts within a fixed number of steps, by compactness. -/
theorem Mortal.uniform (ok : T.Ok) (hm : T.Mortal) : ∃ n, ∀ c, T.IsCfg c → ¬ T.Runs n c := by
  by_contra hcon
  push Not at hcon
  let Ω := Fin T.st × (ℤ → Fin T.sy)
  letI : TopologicalSpace (Fin T.st) := ⊥
  letI : TopologicalSpace (Fin T.sy) := ⊥
  haveI : DiscreteTopology (Fin T.st) := ⟨rfl⟩
  haveI : DiscreteTopology (Fin T.sy) := ⟨rfl⟩
  let cv : Ω → ℕ × (ℤ → ℕ) := fun x => (x.1, fun k => x.2 k)
  let K : ℕ → Set Ω := fun n => {x | T.Runs n (cv x)}
  have Kc : ∀ n, IsClosed (K n) := fun n => by
    let J := {k : ℤ // k ∈ Finset.Icc (-(n : ℤ)) n}
    let φ : Ω → Fin T.st × (J → Fin T.sy) := fun x => (x.1, fun k => x.2 k)
    have cφ : Continuous φ := continuous_fst.prodMk (continuous_pi fun k => (continuous_apply _).comp continuous_snd)
    have : K n = φ ⁻¹' (φ '' K n) := by
      refine Subset.antisymm (subset_preimage_image _ _) fun x ⟨y, hy, e⟩ => ?_
      have e1 := congrArg Prod.fst e
      have e2 := fun k => congrFun (congrArg Prod.snd e) k
      exact Runs.local (d := cv x) hy (congrArg Fin.val e1) fun k k1 k2 =>
        congrArg Fin.val (e2 ⟨k, Finset.mem_Icc.2 ⟨k1, k2⟩⟩)
    rw [this]
    exact (isClosed_discrete _).preimage cφ
  have Kn : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨c, h1, h2⟩ := hcon n
    exact ⟨(⟨c.1, h1.1⟩, fun k => ⟨c.2 k, h1.2 k⟩), h2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n _ h => Runs.pred h) Kn (Kc 0).isCompact Kc
  have hx : ∀ n, T.Runs n (cv x) := fun n => mem_iInter.1 hx n
  -- follow the run
  have ex : ∀ c : {c // T.IsCfg c ∧ ∀ n, T.Runs n c}, ∃ c' : {c // T.IsCfg c ∧ ∀ n, T.Runs n c}, T.Step c.1 c'.1 :=
    fun ⟨c, h1, h2⟩ => by
      obtain ⟨c', s, -⟩ := h2 1
      refine ⟨⟨c', s.isCfg ok h1, fun n => ?_⟩, s⟩
      obtain ⟨c'', s', r⟩ := h2 (n + 1)
      rwa [s.det s']
  choose f hf using ex
  let c0 : {c // T.IsCfg c ∧ ∀ n, T.Runs n c} := ⟨cv x, ⟨x.1.2, fun k => (x.2 k).2⟩, hx⟩
  exact hm (fun n => (f^[n] c0).1) ⟨c0.2.1, fun n => by beta_reduce; rw [Function.iterate_succ_apply']; exact hf _⟩

end TM
end Orthant
