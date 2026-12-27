import Mathlib
set_option linter.all false

/-! # Finite chains given by a list of jumps

`J x` is the list of pairs (rate, new state). On an invariant set `G` every jump decreases `size`, and
the total rate is at most `size`. We study `(e^{tG} h)(x) = ∑ t^k / k! (G^k h)(x)`. -/

open Filter Topology Set

noncomputable section

namespace C01.Chain

variable {X : Type*} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The generator. -/
def gen (J : X → List (ℝ × X)) (h : X → V) (x : X) : V :=
  ((J x).map fun q => q.1 • (h q.2 - h x)).sum

/-- The semigroup, as a power series. -/
def semi (J : X → List (ℝ × X)) (t : ℝ) (h : X → V) (x : X) : V :=
  ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • ((gen J)^[k] h) x

structure Good (J : X → List (ℝ × X)) (G : Set X) (size : X → ℕ) : Prop where
  nonneg : ∀ x ∈ G, ∀ q ∈ J x, 0 ≤ q.1
  mem : ∀ x ∈ G, ∀ q ∈ J x, q.2 ∈ G
  lt : ∀ x ∈ G, ∀ q ∈ J x, size q.2 < size x
  total : ∀ x ∈ G, ((J x).map Prod.fst).sum ≤ size x

/-- Bounded on each level of `size`. -/
def LBdd (G : Set X) (size : X → ℕ) (h : X → V) : Prop :=
  ∀ N : ℕ, ∃ M : ℝ, ∀ x ∈ G, size x ≤ N → ‖h x‖ ≤ M

section lists

lemma norm_list_sum_le {α : Type*} (l : List α) (f : α → V) (g : α → ℝ)
    (h : ∀ a ∈ l, ‖f a‖ ≤ g a) : ‖(l.map f).sum‖ ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb])))

lemma list_sum_congr {α : Type*} {M : Type*} [AddCommMonoid M] {l : List α} {f g : α → M}
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

lemma hasSum_list_sum {α : Type*} (l : List α) (f : α → ℕ → V) (g : α → V)
    (h : ∀ a ∈ l, HasSum (f a) (g a)) :
    HasSum (fun k => (l.map fun a => f a k).sum) ((l.map g).sum) := by
  induction l with
  | nil => simpa using hasSum_zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

end lists

variable {J : X → List (ℝ × X)} {G : Set X} {size : X → ℕ}

lemma gen_congr {h h' : X → V} {x : X} (hx : h x = h' x) (H : ∀ q ∈ J x, h q.2 = h' q.2) :
    gen J h x = gen J h' x :=
  list_sum_congr fun q hq => by rw [H q hq, hx]

lemma gen_comp_clm (L : V →L[ℝ] W) (h : X → V) (x : X) :
    gen J (fun y => L (h y)) x = L (gen J h x) := by
  simp only [gen]
  induction J x with
  | nil => simp
  | cons a l ih => simp [ih]

lemma gen_iter_comp_clm (L : V →L[ℝ] W) (h : X → V) (k : ℕ) :
    (gen J)^[k] (fun y => L (h y)) = fun y => L (((gen J)^[k] h) y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x; exact gen_comp_clm L _ x

lemma gen_sub (h h' : X → V) (x : X) :
    gen J (fun y => h y - h' y) x = gen J h x - gen J h' x := by
  simp only [gen]
  induction J x with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, smul_sub]; abel

lemma gen_const (c : V) (x : X) : gen J (fun _ => c) x = 0 := by simp [gen]

/-- The generator as a positive part minus the exit rate. -/
lemma gen_eq (h : X → ℝ) (x : X) :
    gen J h x = ((J x).map fun q => q.1 * h q.2).sum - ((J x).map Prod.fst).sum * h x := by
  simp only [gen]
  induction J x with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, smul_eq_mul]; ring

section good

variable (H : Good J G size)
include H

lemma Good.total_nonneg {x : X} (hx : x ∈ G) : 0 ≤ ((J x).map Prod.fst).sum :=
  List.sum_nonneg fun a ha => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact H.nonneg x hx q hq

lemma gen_bound {h : X → V} {N : ℕ} {M : ℝ} (hM : ∀ x ∈ G, size x ≤ N → ‖h x‖ ≤ M) {x : X}
    (hx : x ∈ G) (hN : size x ≤ N) : ‖gen J h x‖ ≤ 2 * N * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx hN)
  calc ‖gen J h x‖ ≤ ((J x).map fun q => q.1 * (2 * M)).sum := by
        refine norm_list_sum_le _ _ _ fun q hq => ?_
        rw [norm_smul, Real.norm_of_nonneg (H.nonneg x hx q hq)]
        refine mul_le_mul_of_nonneg_left ?_ (H.nonneg x hx q hq)
        have h1 := hM q.2 (H.mem x hx q hq) ((H.lt x hx q hq).le.trans hN)
        have h2 := hM x hx hN
        linarith [norm_sub_le (h q.2) (h x)]
    _ = ((J x).map Prod.fst).sum * (2 * M) := by rw [← List.sum_map_mul_right]
    _ ≤ N * (2 * M) := by
        refine mul_le_mul_of_nonneg_right ((H.total x hx).trans (by exact_mod_cast hN)) (by linarith)
    _ = 2 * N * M := by ring

lemma gen_iter_bound {h : X → V} {N : ℕ} {M : ℝ} (hM : ∀ x ∈ G, size x ≤ N → ‖h x‖ ≤ M) (k : ℕ) :
    ∀ x ∈ G, size x ≤ N → ‖((gen J)^[k] h) x‖ ≤ (2 * N) ^ k * M := by
  induction k with
  | zero => simpa using hM
  | succ k ih =>
    intro x hx hN
    rw [Function.iterate_succ_apply']
    refine (gen_bound H ih hx hN).trans (le_of_eq (by ring))

end good

/-! ### The power series -/

lemma summable_series [CompleteSpace V] {a : ℕ → V} {C M : ℝ} (ha : ∀ k, ‖a k‖ ≤ C ^ k * M) (t : ℝ) :
    Summable fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • a k := by
  refine Summable.of_norm_bounded (g := fun k => ((|t| * C) ^ k / (k.factorial : ℝ)) * M)
    ((Real.summable_pow_div_factorial _).mul_right M) fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, mul_pow]
  calc |t| ^ k / k.factorial * ‖a k‖ ≤ |t| ^ k / k.factorial * (C ^ k * M) :=
        mul_le_mul_of_nonneg_left (ha k) (by positivity)
    _ = _ := by ring

lemma hasDerivAt_series [CompleteSpace V] {a : ℕ → V} {C M : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C ^ k * M) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • a k)
      (∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • a (k + 1)) t := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (ha 0)
  set R : ℝ := |t| + 1
  have hR : 0 ≤ R := by positivity
  have ht : t ∈ Metric.ball (0 : ℝ) R := by simp [R]
  have key := hasDerivAt_tsum_of_isPreconnected
    (u := fun k : ℕ => (k * R ^ (k - 1) / (k.factorial : ℝ)) * (C ^ k * M))
    (g := fun (k : ℕ) (t : ℝ) => (t ^ k / (k.factorial : ℝ)) • a k)
    (g' := fun (k : ℕ) (t : ℝ) => (k * t ^ (k - 1) / (k.factorial : ℝ)) • a k)
    (t := Metric.ball (0 : ℝ) R) (y₀ := t) (y := t) ?_ Metric.isOpen_ball
    (convex_ball _ _).isPreconnected ?_ ?_ ht (summable_series ha t) ht
  · convert key using 1
    have hs : Summable fun k : ℕ => (k * t ^ (k - 1) / (k.factorial : ℝ)) • a k := by
      rw [← summable_nat_add_iff 1]
      refine (summable_series (a := fun k => a (k + 1)) (C := C) (M := C * M) (fun k => ?_) t).congr
        fun k => ?_
      · refine (ha (k + 1)).trans (le_of_eq (by ring))
      · rw [Nat.factorial_succ]; congr 1; push_cast; field_simp
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, zero_add]
    refine tsum_congr fun k => ?_
    rw [Nat.factorial_succ]; congr 1; push_cast; field_simp
  · rw [← summable_nat_add_iff 1]
    refine ((Real.summable_pow_div_factorial (R * C)).mul_right (C * M)).congr fun k => ?_
    rw [Nat.factorial_succ]; push_cast; field_simp; ring_nf
  · intro k y _
    simpa using ((hasDerivAt_pow k y).div_const (k.factorial : ℝ)).smul_const (a k)
  · intro k y hy
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    refine mul_le_mul ?_ (ha k) (norm_nonneg _) (by positivity)
    gcongr

section good2

variable [CompleteSpace V] (H : Good J G size)
include H

lemma hasSum_semi {h : X → V} (hb : LBdd G size h) {x : X} (hx : x ∈ G) (t : ℝ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • ((gen J)^[k] h) x) (semi J t h x) := by
  obtain ⟨M, hM⟩ := hb (size x)
  exact (summable_series (fun k => gen_iter_bound H hM k x hx le_rfl) t).hasSum

lemma LBdd.gen {h : X → V} (hb : LBdd G size h) : LBdd G size (gen J h) := fun N => by
  obtain ⟨M, hM⟩ := hb N
  exact ⟨_, fun x hx hN => gen_bound H hM hx hN⟩

/-- `G (e^{tG} h) = e^{tG} (G h)`. -/
lemma gen_semi {h : X → V} (hb : LBdd G size h) {x : X} (hx : x ∈ G) (t : ℝ) :
    Chain.gen J (semi J t h) x = semi J t (Chain.gen J h) x := by
  refine HasSum.unique (f := fun k : ℕ => (t ^ k / (k.factorial : ℝ)) •
    ((Chain.gen J)^[k] (Chain.gen J h)) x) ?_ (hasSum_semi H (LBdd.gen H hb) hx t)
  have := hasSum_list_sum (J x) (fun q k => q.1 • ((t ^ k / (k.factorial : ℝ)) • ((Chain.gen J)^[k] h) q.2
    - (t ^ k / (k.factorial : ℝ)) • ((Chain.gen J)^[k] h) x))
    (fun q => q.1 • (semi J t h q.2 - semi J t h x)) fun q hq =>
      ((hasSum_semi H hb (H.mem x hx q hq) t).sub (hasSum_semi H hb hx t)).const_smul q.1
  refine this.congr_fun fun k => ?_
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', Chain.gen, List.smul_sum, List.map_map]
  refine list_sum_congr fun q _ => ?_
  simp only [Function.comp, ← smul_sub]
  rw [smul_comm]

lemma hasDerivAt_semi {h : X → V} (hb : LBdd G size h) {x : X} (hx : x ∈ G) (t : ℝ) :
    HasDerivAt (fun t => semi J t h x) (Chain.gen J (semi J t h) x) t := by
  obtain ⟨M, hM⟩ := hb (size x)
  rw [gen_semi H hb hx]
  simp only [semi, ← Function.iterate_succ_apply]
  exact hasDerivAt_series (by positivity) (fun k => gen_iter_bound H hM k x hx le_rfl) t

end good2

lemma semi_zero (h : X → V) (x : X) : semi J 0 h x = h x := by
  rw [semi, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

/-! ### Comparison -/

/-- A supersolution of the backward equation with nonnegative initial values stays nonnegative. -/
theorem nonneg_of_supersolution (H : Good J G size) {D D' : ℝ → X → ℝ}
    (hD : ∀ x ∈ G, ∀ t, HasDerivAt (fun t => D t x) (D' t x) t)
    (hge : ∀ x ∈ G, ∀ t, 0 ≤ t → gen J (D t) x ≤ D' t x) (h0 : ∀ x ∈ G, 0 ≤ D 0 x) :
    ∀ x ∈ G, ∀ t, 0 ≤ t → 0 ≤ D t x := by
  suffices h : ∀ n, ∀ x ∈ G, size x < n → ∀ t, 0 ≤ t → 0 ≤ D t x from
    fun x hx => h (size x + 1) x hx (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x _ h; omega
  | succ n ih =>
    intro x hx hn t ht
    set r := ((J x).map Prod.fst).sum
    have hd : ∀ s, HasDerivAt (fun s => Real.exp (r * s) * D s x)
        (Real.exp (r * s) * (r * D s x + D' s x)) s := fun s => by
      have h1 : HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * s) * r) s := by
        simpa using ((hasDerivAt_id s).const_mul r).exp
      convert h1.mul (hD x hx s) using 1; ring
    have hmono : MonotoneOn (fun s => Real.exp (r * s) * D s x) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici, mem_Ioi] at hs
      rw [(hd s).deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have h1 := hge x hx s hs.le
      rw [gen_eq] at h1
      have h2 : 0 ≤ ((J x).map fun q => q.1 * D s q.2).sum := by
        refine List.sum_nonneg fun a ha => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
        exact mul_nonneg (H.nonneg x hx q hq)
          (ih q.2 (H.mem x hx q hq) (by have := H.lt x hx q hq; omega) s hs.le)
      linarith
    have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [mul_zero, Real.exp_zero, one_mul] at h1
    exact nonneg_of_mul_nonneg_right ((h0 x hx).trans h1) (Real.exp_pos _)

section good3

variable [CompleteSpace V] (H : Good J G size)
include H

lemma semi_nonneg {h : X → ℝ} (hb : LBdd G size h) (h0 : ∀ x ∈ G, 0 ≤ h x) {x : X} (hx : x ∈ G)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ semi J t h x :=
  nonneg_of_supersolution H (D := fun t => semi J t h) (D' := fun t => gen J (semi J t h))
    (fun x hx t => hasDerivAt_semi H hb hx t) (fun _ _ _ _ => le_rfl)
    (fun x hx => by simpa [semi_zero] using h0 x hx) x hx t ht

lemma semi_comp_clm [CompleteSpace W] (L : V →L[ℝ] W) {h : X → V} (hb : LBdd G size h) {x : X}
    (hx : x ∈ G) (t : ℝ) : semi J t (fun y => L (h y)) x = L (semi J t h x) := by
  rw [semi, ← ((hasSum_semi H hb hx t).mapL L).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [gen_iter_comp_clm, map_smul]

lemma semi_congr {h h' : X → V} (hh : ∀ x ∈ G, h x = h' x) {x : X} (hx : x ∈ G) (t : ℝ) :
    semi J t h x = semi J t h' x := by
  have : ∀ k, ∀ x ∈ G, ((gen J)^[k] h) x = ((gen J)^[k] h') x := by
    intro k
    induction k with
    | zero => exact hh
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact gen_congr (ih x hx) fun q hq => ih q.2 (H.mem x hx q hq)
  exact tsum_congr fun k => by rw [this k x hx]

omit [CompleteSpace V] in
lemma LBdd.sub {h h' : X → V} (hb : LBdd G size h) (hb' : LBdd G size h') :
    LBdd G size fun y => h y - h' y := fun N => by
  obtain ⟨M, hM⟩ := hb N; obtain ⟨M', hM'⟩ := hb' N
  exact ⟨M + M', fun x hx hN => (norm_sub_le _ _).trans (add_le_add (hM x hx hN) (hM' x hx hN))⟩

omit [CompleteSpace V] H in
lemma LBdd.const (c : V) : LBdd G size fun _ => c := fun _ => ⟨‖c‖, fun _ _ _ => le_rfl⟩

omit [CompleteSpace V] H in
lemma LBdd.of_le {h : X → V} {M : ℝ} (hM : ∀ x ∈ G, ‖h x‖ ≤ M) : LBdd G size h :=
  fun _ => ⟨M, fun x hx _ => hM x hx⟩

lemma semi_const (c : V) {x : X} (hx : x ∈ G) (t : ℝ) : semi J t (fun _ => c) x = c := by
  rw [semi, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h0 : gen J (fun _ : X => c) = fun _ => 0 := funext fun y => gen_const c y
    have : ∀ k, (gen J)^[k] (fun _ : X => (0 : V)) = fun _ => 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; exact funext fun y => gen_const 0 y
    rw [Function.iterate_succ_apply, h0, this]; simp

lemma semi_sub {h h' : X → V} (hb : LBdd G size h) (hb' : LBdd G size h') {x : X} (hx : x ∈ G)
    (t : ℝ) : semi J t (fun y => h y - h' y) x = semi J t h x - semi J t h' x := by
  have key : ∀ k, (gen J)^[k] (fun y => h y - h' y) =
      fun y => ((gen J)^[k] h) y - ((gen J)^[k] h') y := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; funext y; rw [gen_sub]
                   simp only [Function.iterate_succ_apply']
  rw [semi, ← ((hasSum_semi H hb hx t).sub (hasSum_semi H hb' hx t)).tsum_eq]
  exact tsum_congr fun k => by rw [key, smul_sub]

lemma semi_mono {h h' : X → ℝ} (hb : LBdd G size h) (hb' : LBdd G size h')
    (hh : ∀ x ∈ G, h x ≤ h' x) {x : X} (hx : x ∈ G) {t : ℝ} (ht : 0 ≤ t) :
    semi J t h x ≤ semi J t h' x := by
  have := semi_nonneg H (LBdd.sub H hb' hb) (fun x hx => sub_nonneg.2 (hh x hx)) hx ht
  rw [semi_sub H hb' hb hx] at this
  linarith

/-- Contractivity. -/
lemma norm_semi_le {h : X → V} {M : ℝ} (hM : ∀ x ∈ G, ‖h x‖ ≤ M) {x : X} (hx : x ∈ G) {t : ℝ}
    (ht : 0 ≤ t) : ‖semi J t h x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  refine NormedSpace.norm_le_dual_bound ℝ _ hM0 fun f => ?_
  have hf : ∀ y ∈ G, |f (h y)| ≤ M * ‖f‖ := fun y hy => by
    rw [mul_comm]; exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _))
  have hb : LBdd G size fun y => f (h y) := LBdd.of_le hf
  rw [← semi_comp_clm H f (LBdd.of_le hM) hx, Real.norm_eq_abs, abs_le]
  constructor
  · rw [← semi_const H (-(M * ‖f‖)) hx t]
    exact semi_mono H (LBdd.const _) hb (fun y hy => (abs_le.1 (hf y hy)).1) hx ht
  · rw [← semi_const H (M * ‖f‖) hx t]
    exact semi_mono H hb (LBdd.const _) (fun y hy => (abs_le.1 (hf y hy)).2) hx ht

lemma LBdd.semi {h : X → V} {M : ℝ} (hM : ∀ x ∈ G, ‖h x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    LBdd G size (semi J t h) := LBdd.of_le fun _ hx => norm_semi_le H hM hx ht

/-- Uniqueness for the backward equation, for real functions. -/
lemma eq_zero_of_solution {D : ℝ → X → ℝ}
    (hD : ∀ x ∈ G, ∀ t, HasDerivAt (fun t => D t x) (gen J (D t) x) t)
    (h0 : ∀ x ∈ G, D 0 x = 0) {x : X} (hx : x ∈ G) {t : ℝ} (ht : 0 ≤ t) : D t x = 0 := by
  refine le_antisymm ?_ (nonneg_of_supersolution H hD (fun _ _ _ _ => le_rfl)
    (fun x hx => (h0 x hx).ge) x hx t ht)
  have h1 : ∀ t x, gen J (fun y => -D t y) x = -gen J (D t) x := fun t x => by
    have := gen_sub (J := J) (fun _ => (0 : ℝ)) (D t) x
    simpa [gen_const] using this
  have := nonneg_of_supersolution H (D := fun t x => -D t x) (D' := fun t x => -gen J (D t) x)
    (fun x hx t => (hD x hx t).neg) (fun x _ t _ => (h1 t x).le)
    (fun x hx => by simp [h0 x hx]) x hx t ht
  linarith

/-- The semigroup law. -/
theorem semi_add {h : X → V} {M : ℝ} (hM : ∀ x ∈ G, ‖h x‖ ≤ M) {x : X} (hx : x ∈ G) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : semi J (s + t) h x = semi J s (semi J t h) x := by
  refine (NormedSpace.eq_iff_forall_dual_eq (𝕜 := ℝ)).2 fun f => ?_
  have hb : LBdd G size h := LBdd.of_le hM
  have hfb : LBdd G size fun y => f (h y) := LBdd.of_le (M := ‖f‖ * M) fun y hy =>
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _))
  have hbt : LBdd G size (semi J t h) := LBdd.semi H hM ht
  have hfbt : LBdd G size fun y => f (semi J t h y) := LBdd.of_le (M := ‖f‖ * M) fun y hy =>
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_semi_le H hM hy ht) (norm_nonneg _))
  rw [← semi_comp_clm H f hb hx, ← semi_comp_clm H f hbt hx, ← sub_eq_zero]
  refine eq_zero_of_solution H (D := fun s y => semi J (s + t) (fun y => f (h y)) y -
    semi J s (fun y => f (semi J t h y)) y) (fun y hy s => ?_) (fun y hy => ?_) hx hs
  · rw [gen_sub]
    exact ((hasDerivAt_semi H hfb hy (s + t)).comp_add_const s t).sub (hasDerivAt_semi H hfbt hy s)
  · simp [semi_zero, semi_comp_clm H f hb hy]

/-- Eigenfunctions of the generator are eigenfunctions of the semigroup. -/
lemma semi_eigen {h : X → V} {c : ℝ} (hh : ∀ x ∈ G, gen J h x = c • h x) {x : X} (hx : x ∈ G)
    (t : ℝ) : semi J t h x = Real.exp (c * t) • h x := by
  have key : ∀ k, ∀ x ∈ G, ((gen J)^[k] h) x = c ^ k • h x := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', gen_congr (h' := fun y => (c ^ k • ContinuousLinearMap.id ℝ V) (h y))
        (by simpa using ih x hx) (fun q hq => by simpa using ih q.2 (H.mem x hx q hq)), gen_comp_clm,
        hh x hx]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, pow_succ, mul_smul]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [← ((NormedSpace.expSeries_div_summable (𝔸 := ℝ) (c * t)).hasSum.smul_const (h x)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [key k x hx, smul_smul]; congr 1; rw [mul_pow]; ring

end good3

/-- Intertwining with a map of the states. -/
lemma semi_comp {X' : Type*} {J' : X' → List (ℝ × X')} (φ : X → X')
    (hφ : ∀ (h : X' → V) (x : X), gen J (fun y => h (φ y)) x = gen J' h (φ x)) (h : X' → V) (x : X)
    (t : ℝ) : semi J t (fun y => h (φ y)) x = semi J' t h (φ x) := by
  have key : ∀ k, (gen J)^[k] (fun y => h (φ y)) = fun y => ((gen J')^[k] h) (φ y) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
                   exact funext fun y => hφ _ y
  exact tsum_congr fun k => by rw [key]

end C01.Chain
