import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
open scoped Classical
noncomputable section
namespace TwoClasses
variable {Q : Type} [Fintype Q]
/- A transformation monoid with a primitive group of units. -/
structure Action (Q : Type) where
  M : Set (Q → Q)
  ident : id ∈ M
  mul : ∀ {u v}, u ∈ M → v ∈ M → u ∘ v ∈ M
  trans : ∀ x y : Q, ∃ g : Equiv.Perm Q, ⇑g ∈ M ∧ ⇑g.symm ∈ M ∧ g x = y
  primitive : ∀ R : Q → Q → Prop, Equivalence R →
    (∀ (g : Equiv.Perm Q), ⇑g ∈ M → ⇑g.symm ∈ M → ∀ x y, R x y → R (g x) (g y)) →
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y)
structure Witness (Q : Type) [Fintype Q] extends Action Q where
  t : Q → Q
  ht : t ∈ M
  mn : ∀ u ∈ M, (univ.image t).card ≤ (univ.image u).card
  pos : 1 < (univ.image t).card
  small : (univ.image t).card < Fintype.card Q
namespace Witness
variable (D : Witness Q)
def R := univ.image D.t
def colors (x y : Q) := ∀ u ∈ D.M, D.t (u x) = D.t (u y)
def adj (x y : Q) := ∀ u ∈ D.M, D.t (u x) ≠ D.t (u y)
def N (x : Q) := univ.filter (D.adj x)
def Cs := (univ : Finset (Finset Q)).filter (fun c => ∃ u ∈ D.M, c = D.R.image u)
def star (x : Q) := D.Cs.filter (fun c => x ∈ c)
theorem separated {x y : Q} (h : D.colors x y) : x = y := by
  have eq : Equivalence D.colors :=
    ⟨fun _ _ _ => rfl, fun h u hu => (h u hu).symm,
       fun h k u hu => (h u hu).trans (k u hu)⟩
  have stable : ∀ g : Equiv.Perm Q, ⇑g ∈ D.M → ⇑g.symm ∈ D.M →
      ∀ x y, D.colors x y → D.colors (g x) (g y) :=
    fun g hg _ x y e u hu => e _ (D.mul hu hg)
  rcases D.primitive _ eq stable with p|p
  · exact p _ _ h
  · obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp D.pos
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact (hne (p i j id D.ident)).elim
theorem commute {x y : Q} (h : D.adj x y) : D.adj y x :=
  fun u hu => (h u hu).symm
theorem no {x : Q} : ¬ D.adj x x := fun h => h id D.ident rfl
theorem apply_adj {u} (hu : u ∈ D.M) {x y} (a : D.adj x y) : D.adj (u x) (u y) :=
  fun _ hv => a _ (D.mul hv hu)
@[simp] theorem memN {x y} : y ∈ D.N x ↔ D.adj x y := by simp [N]
theorem regular (x y : Q) : (D.N x).card = (D.N y).card := by
  suffices h : ∀ a b, (D.N a).card ≤ (D.N b).card from (h _ _).antisymm (h _ _)
  intro a b
  obtain ⟨g,hg,_,rfl⟩ := D.trans a b
  exact card_le_card_of_injOn g (fun i hi => D.memN.mpr (D.apply_adj hg (D.memN.mp hi)))
    g.injective.injOn

theorem imageR {u} (hu : u ∈ D.M) : D.R.card ≤ (D.R.image u).card := by
  have m := D.mn _ (D.mul hu D.ht)
  rw [image_comp] at m
  exact m
theorem Rmem : D.R ∈ D.Cs :=
  mem_filter.mpr ⟨mem_univ _,id,D.ident,by simp⟩
theorem cardC {c} (hc : c ∈ D.Cs) : c.card = D.R.card := by
  obtain ⟨u,hu,rfl⟩ := (mem_filter.mp hc).2
  exact card_image_le.antisymm (D.imageR hu)
theorem imageC {c} (hc : c ∈ D.Cs) {u} (hu : u ∈ D.M) : c.image u ∈ D.Cs := by
  obtain ⟨v,hv,rfl⟩ := (mem_filter.mp hc).2
  exact mem_filter.mpr ⟨mem_univ _,u ∘ v,D.mul hu hv,image_comp.symm⟩
theorem rainbow {c} (hc : c ∈ D.Cs) {u} (hu : u ∈ D.M) :
    c.image (D.t ∘ u) = D.R := by
  have sub : c.image (D.t ∘ u) ⊆ D.R := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_univ _)
  exact eq_of_subset_of_card_le sub (D.cardC (D.imageC hc (D.mul D.ht hu))).ge
theorem proper {c} (hc : c ∈ D.Cs) {u} (hu : u ∈ D.M) :
    Set.InjOn (D.t ∘ u) ↑c :=
  card_image_iff.mp (by rw [D.rainbow hc hu,D.cardC hc])
theorem clique {c} (hc : c ∈ D.Cs) {x y} (hx : x ∈ c) (hy : y ∈ c) (ne : x ≠ y) :
    D.adj x y := fun _ hu e => ne (D.proper hc hu hx hy e)
theorem starMap {x c} (hx : c ∈ D.star x) {g : Equiv.Perm Q} (hg : ⇑g ∈ D.M) :
    c.image g ∈ D.star (g x) :=
  mem_filter.mpr ⟨D.imageC (mem_filter.mp hx).1 hg,mem_image_of_mem _ (mem_filter.mp hx).2⟩
theorem constStar (x y : Q) : (D.star x).card = (D.star y).card := by
  suffices h : ∀ a b, (D.star a).card ≤ (D.star b).card from (h _ _).antisymm (h _ _)
  intro a b
  obtain ⟨g,hg,_,rfl⟩ := D.trans a b
  exact card_le_card_of_injOn (image g) (fun _ hi => D.starMap hi hg)
    (image_injective g.injective).injOn
theorem starPos (x : Q) : 0 < (D.star x).card := by
  rw [D.constStar x (D.t x)]
  exact card_pos.mpr ⟨D.R,mem_filter.mpr ⟨D.Rmem,mem_image_of_mem _ (mem_univ x)⟩⟩
theorem distinguish {x z : Q} (ne : x ≠ z) : ∃ c ∈ D.Cs, x ∈ c ∧ z ∉ c := by
  let E := fun i j => D.star i = D.star j
  have stable : ∀ g : Equiv.Perm Q, ⇑g ∈ D.M → ⇑g.symm ∈ D.M →
      ∀ i j, E i j → E (g i) (g j) := by
    intro g _ hg i j e
    apply eq_of_subset_of_card_le _ (D.constStar _ _).ge
    intro c hc
    have cc := (mem_filter.mp hc).1
    have v := D.starMap hc hg
    rw [Equiv.symm_apply_apply,show D.star i = D.star j from e] at v
    obtain ⟨y,hy,eq⟩ := mem_image.mp (mem_filter.mp v).2
    exact mem_filter.mpr ⟨cc,by rw [←eq,Equiv.apply_symm_apply];exact hy⟩
  have eq : Equivalence E := ⟨fun _ => rfl,fun h => Eq.symm h,fun h k => Eq.trans h k⟩
  rcases D.primitive _ eq stable with h|h
  · by_contra! k
    apply ne
    apply h _ _
    refine eq_of_subset_of_card_le ?_ (D.constStar _ _).ge
    intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,k c (mem_filter.mp hc).1 (mem_filter.mp hc).2⟩
  · have er : D.R = univ := by
      apply eq_univ_of_forall
      intro w
      have hx : D.R ∈ D.star x := by
        rw [show D.star x = D.star (D.t x) from h _ _]
        exact mem_filter.mpr ⟨D.Rmem,mem_image_of_mem _ (mem_univ _)⟩
      rw [show D.star x = D.star w from h _ _] at hx
      exact (mem_filter.mp hx).2
    have lt : D.R.card < Fintype.card Q := D.small
    rw [er,card_univ] at lt
    exact (lt_irrefl _ lt).elim
theorem diff {x y : Q} (ne : x ≠ y) {z} (nz : x ≠ z)
    (sub : ∀ i, D.adj x i → i ≠ z → D.adj y i) : False := by
  obtain ⟨c,hc,hx,hz⟩ := D.distinguish nz
  apply ne
  apply D.separated
  intro u hu
  have j : D.t (u y) ∈ c.image (D.t ∘ u) := by
    rw [D.rainbow hc hu]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨i,hi,e⟩ := mem_image.mp j
  by_cases q : x = i
  · subst i; exact e
  · exact (sub i (D.clique hc hx hi q) (by rintro rfl; contradiction) u hu e.symm).elim
theorem counts {u} (hu : u ∈ D.M) (y z : Q) (hy : y ∈ D.R) :
    (univ.filter (fun i => D.t (u i) = y)).card * (D.star z).card = D.Cs.card := by
  let A := univ.filter (fun i => D.t (u i) = y)
  have hit (c) (hc : c ∈ D.Cs) : (A.filter (fun i => i ∈ c)).card = 1 := by
    rw [card_eq_one]
    have t : y ∈ c.image (D.t ∘ u) := by rw [D.rainbow hc hu]; exact hy
    obtain ⟨x,hx,hxy⟩ := mem_image.mp t
    use x
    ext i
    simp only [A,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨hi,hc'⟩
      exact D.proper hc hu hc' hx (hi.trans hxy.symm)
    · rintro rfl; exact ⟨hxy,hx⟩
  calc
    _ = ∑ i ∈ A, (D.star i).card :=
      (sum_eq_card_nsmul (b := (D.star z).card) (fun i _ => D.constStar i z)).symm
    _ = ∑ i ∈ A, ∑ c ∈ D.Cs, if i ∈ c then 1 else (0:ℕ) := by
      apply sum_congr rfl; intro i _; rw [star,card_filter]
    _ = ∑ c ∈ D.Cs, ∑ i ∈ A, if i ∈ c then 1 else (0:ℕ) := sum_comm
    _ = _ := by
      rw [card_eq_sum_ones D.Cs]
      apply sum_congr rfl; intro c hc; rw [←card_filter,hit c hc]
theorem balanced {u v} (hu : u ∈ D.M) (hv : v ∈ D.M) (x : Q) :
    (univ.filter (fun i => D.t (u i) = D.t x)).card =
      (univ.filter (fun i => D.t (v i) = D.t x)).card := by
  have hx : D.t x ∈ D.R := mem_image_of_mem _ (mem_univ _)
  exact Nat.eq_of_mul_eq_mul_right (D.starPos x)
    ((D.counts hu _ x hx).trans (D.counts hv _ x hx).symm)
variable {f : Q → Q} {a b : Q} {S : Finset Q}
theorem two_colors (hf : f ∈ D.M) (his : Set.InjOn f ↑S)
    (hK : ∀ x, x ∉ S → f x = a ∨ f x = b)
    {y} (hy : y ∉ S.image f) {u} (hu : u ∈ D.M) :
    D.t (u y) = D.t (u a) ∨ D.t (u y) = D.t (u b) := by
  by_contra! h
  let X := univ.filter (fun i => D.t (u (f i)) = D.t (u y))
  let Y := univ.filter (fun i => D.t (u i) = D.t (u y))
  have sub : X ⊆ S := by
    intro i hi
    by_contra n
    have m : D.t (u (f i)) = D.t (u y) := (mem_filter.mp hi).2
    rcases hK i n with e|e
    · rw [e] at m; exact h.1 m.symm
    · rw [e] at m; exact h.2 m.symm
  have inY : X.image f ⊆ Y := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have eq : X.image f = Y := by
    refine eq_of_subset_of_card_le inY ?_
    rw [card_image_of_injOn (his.mono sub)]
    exact (D.balanced hu (D.mul hu hf) (u y)).le
  exact hy ((image_subset_image sub) (eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,rfl⟩ : y ∈ Y)))
theorem matching (hf : f ∈ D.M) (his : Set.InjOn f ↑S)
    (hK : ∀ x, x ∉ S → f x = a ∨ f x = b)
    {y} (hy : y ∉ S.image f) :
    ((D.N y).filter (fun z => z ∉ S.image f)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨h3,h4⟩ := mem_filter.mp hz
  apply D.separated
  intro u hu
  have Y := D.two_colors hf his hK hy hu
  have X := D.two_colors hf his hK h2 hu
  have Z := D.two_colors hf his hK h4 hu
  have ne1 := D.memN.mp h1 u hu
  have ne2 := D.memN.mp h3 u hu
  grind
def extN (S : Finset Q) (x : Q) := (D.N x).filter (fun i => i ∈ S)
def din (S : Finset Q) (x : Q) := ((D.N x).filter (fun i => i ∉ S)).card
def de (S : Finset Q) (x : Q) := (D.extN S x).card
theorem total (S : Finset Q) (x : Q) : D.de S x + D.din S x = (D.N x).card :=
  card_filter_add_card_filter_not _
theorem ext_eq (S : Finset Q) (x : Q) : D.extN S x = S.filter (D.adj x) := by
  ext i
  simp only [extN,mem_filter,memN]
  exact and_comm
theorem double (S : Finset Q) (z : Q) : ∑ x, D.de S x = S.card * (D.N z).card := by
  calc
    _ = ∑ x : Q, ∑ i ∈ S, if D.adj i x then 1 else (0:ℕ) := by
      apply sum_congr rfl; intro x _
      rw [de,ext_eq,card_filter]
      apply sum_congr rfl; intro i _
      rw [show D.adj x i ↔ D.adj i x from ⟨D.commute,D.commute⟩]
    _ = ∑ i ∈ S, ∑ x : Q, if D.adj i x then 1 else (0:ℕ) := sum_comm
    _ = _ := by
      apply sum_eq_card_nsmul
      intro i _
      rw [←card_filter]
      exact D.regular i z

theorem sumdin (S : Finset Q) (z : Q) :
    ∑ x, D.din S x = Sᶜ.card * (D.N z).card := by
  have e : D.din S = D.de Sᶜ := by
    funext i
    simp [din,de,extN]
  rw [e,D.double Sᶜ z]
theorem extSub (hf : f ∈ D.M) (S : Finset Q) (x : Q) :
    (D.extN S x).image f ⊆ D.extN (S.image f) (f x) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨h,k⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨D.memN.mpr (D.apply_adj hf (D.memN.mp h)),mem_image_of_mem f k⟩
theorem extCard (his : Set.InjOn f ↑S) (x : Q) :
    ((D.extN S x).image f).card = D.de S x :=
  card_image_of_injOn (his.mono (fun _ h => (mem_filter.mp h).2))
theorem internal (hf : f ∈ D.M) (his : Set.InjOn f ↑S) (x : Q) :
    D.din (S.image f) (f x) ≤ D.din S x := by
  have e := card_le_card (D.extSub hf S x)
  rw [D.extCard his] at e
  change D.de S x ≤ D.de (S.image f) (f x) at e
  have e1 := D.total S x
  have e2 := D.total (S.image f) (f x)
  have e3 := D.regular x (f x)
  omega
theorem monotone (hf : f ∈ D.M) (his : Set.InjOn f ↑S) (z : Q) :
    ∑ x ∈ Sᶜ, D.din S x ≤ ∑ x ∈ (S.image f)ᶜ, D.din (S.image f) x := by
  have h : (∑ x ∈ S.image f, D.din (S.image f) x) ≤ ∑ x ∈ S, D.din S x := by
    rw [sum_image his]
    exact sum_le_sum (fun x _ => D.internal hf his x)
  have v := sum_add_sum_compl S (D.din S)
  have w := sum_add_sum_compl (S.image f) (D.din (S.image f))
  rw [D.sumdin S z,card_compl] at v
  rw [D.sumdin _ z,card_compl,card_image_of_injOn his] at w
  omega
def Separate (f : Q → Q) (S : Finset Q) := ∀ i, i ∉ S → f i ∉ S.image f
theorem saturation (hf : f ∈ D.M) (his : Set.InjOn f ↑S) {x}
    (e : D.din S x = D.din (S.image f) (f x)) :
    (D.extN S x).image f = D.extN (S.image f) (f x) := by
  refine eq_of_subset_of_card_le (D.extSub hf S x) ?_
  rw [D.extCard his]
  change D.de (S.image f) (f x) ≤ D.de S x
  have e1 := D.total S x
  have e2 := D.total (S.image f) (f x)
  have e3 := D.regular x (f x)
  omega
theorem shared (hf : f ∈ D.M) (his : Set.InjOn f ↑S) {x y : Q}
    (h : f x = f y) (ex : D.din S x = D.din (S.image f) (f x))
    (ey : D.din S y = D.din (S.image f) (f y))
    {i} (hi : D.adj x i) (hs : i ∈ S) : D.adj y i := by
  have E := D.saturation hf his ex
  rw [h,← D.saturation hf his ey] at E
  have u := mem_image_of_mem f
    (show i ∈ D.extN S x from mem_filter.mpr ⟨D.memN.mpr hi,hs⟩)
  rw [E] at u
  obtain ⟨k,hk,ek⟩ := mem_image.mp u
  have ki : k = i := his (mem_filter.mp hk).2 hs ek
  subst k
  exact D.memN.mp (mem_filter.mp hk).1
theorem toward (sep : Separate f S) (hf : f ∈ D.M) {x}
    (pos : 0 < D.din S x) : 0 < D.din (S.image f) (f x) := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨h,k⟩ := mem_filter.mp hi
  exact card_pos.mpr ⟨f i,mem_filter.mpr ⟨D.memN.mpr (D.apply_adj hf (D.memN.mp h)),sep i k⟩⟩
theorem nonzero (sep : Separate f S) (hf : f ∈ D.M) (his : Set.InjOn f ↑S)
    {x y : Q} (ne : x ≠ y) (h : f x = f y) : 1 ≤ D.din S x := by
  by_contra! k
  have v := D.internal hf his x
  have ex : D.din S x = D.din (S.image f) (f x) := by omega
  have ey : D.din S y = D.din (S.image f) (f y) := by
    rw [← h]
    by_contra hy
    have w := D.toward sep hf (x := y) (by omega)
    rw [← h] at w
    omega
  apply D.diff ne ne
  intro i hi _
  apply D.shared hf his h ex ey hi
  by_contra q
  have p : 0 < D.din S x :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨D.memN.mpr hi,q⟩⟩
  omega
theorem equal_one (sep : Separate f S) (hf : f ∈ D.M) (his : Set.InjOn f ↑S)
    (pairs : ∀ x, x ∉ S → ∃ y, x ≠ y ∧ f x = f y)
    (bound : ∀ y, y ∉ S.image f → D.din (S.image f) y ≤ 1)
    (z : Q) : ∀ x, x ∉ S → D.din S x = 1 := by
  have lower : ∀ i ∈ Sᶜ, (1:ℕ) ≤ D.din S i := by
    intro i hi
    obtain ⟨y,h,e⟩ := pairs i (mem_compl.mp hi)
    exact D.nonzero sep hf his h e
  have p := D.monotone hf his z
  have q : (∑ i ∈ (S.image f)ᶜ, D.din (S.image f) i) ≤ ∑ _ ∈ (S.image f)ᶜ, (1:ℕ) :=
    sum_le_sum (fun i hi => bound i (mem_compl.mp hi))
  have e : (∑ _ ∈ Sᶜ, (1:ℕ)) = ∑ i ∈ Sᶜ, D.din S i := by
    apply le_antisymm (sum_le_sum lower)
    refine (p.trans q).trans ?_
    simp [card_compl,card_image_of_injOn his]
  exact fun x hx => (sum_eq_sum_iff_of_le lower |>.mp e x (mem_compl.mpr hx)).symm
theorem impossible (sep : Separate f S) (hf : f ∈ D.M) (his : Set.InjOn f ↑S)
    {x y : Q} (ne : x ≠ y) (h : f x = f y)
    (hx : D.din S x = 1) (hy : D.din S y = 1) : False := by
  have v := D.internal hf his x
  have w := D.toward sep hf (x := x) (by omega)
  have ex : D.din S x = D.din (S.image f) (f x) := by omega
  have ey : D.din S y = D.din (S.image f) (f y) := by rw [← h]; omega
  obtain ⟨z,ez⟩ := card_eq_one.mp hx
  have vz : z ∈ (D.N x).filter (fun i => i ∉ S) := by rw [ez]; simp
  have nz : x ≠ z := by
    rintro rfl
    exact D.no (D.memN.mp (mem_filter.mp vz).1)
  apply D.diff ne nz
  intro i hi iz
  apply D.shared hf his h ex ey hi
  by_contra q
  have p : i ∈ (D.N x).filter (fun i => i ∉ S) := mem_filter.mpr ⟨D.memN.mpr hi,q⟩
  rw [ez] at p
  exact iz (mem_singleton.mp p)
end Witness

/-- Every singular transformation with at most two multiply-hit outputs
    synchronizes in a transformation monoid with primitive units. -/
theorem synchronization (A : Action Q) (f : Q → Q) (hf : f ∈ A.M)
    (sing : ¬Function.Injective f) (a b : Q)
    (two : ∀ x y, x ≠ y → f x = f y → f x = a ∨ f x = b) :
    ∃ w ∈ A.M, ∀ x y, w x = w y := by
  by_contra none
  let M : Finset (Q → Q) := univ.filter (fun i => i ∈ A.M)
  obtain ⟨t,ht,htmin⟩ := exists_min_image M (fun u => (univ.image u).card)
    ⟨id,mem_filter.mpr ⟨mem_univ _,A.ident⟩⟩
  have tm : t ∈ A.M := (mem_filter.mp ht).2
  have mn : ∀ u ∈ A.M, (univ.image t).card ≤ (univ.image u).card :=
    fun u hu => htmin u (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have pos : 1 < (univ.image t).card := by
    by_contra! e
    exact none ⟨t,tm,fun x y => card_le_one.mp e _ (mem_image_of_mem _ (mem_univ x))
      _ (mem_image_of_mem _ (mem_univ y))⟩
  have sm : (univ.image t).card < Fintype.card Q := by
    apply lt_of_le_of_lt (mn f hf)
    rw [←card_univ]
    exact lt_of_le_of_ne card_image_le (fun h => sing (fun x y e =>
      (card_image_iff.mp h) (mem_univ _) (mem_univ _) e))
  let D : Witness Q := ⟨A,t,tm,mn,pos,sm⟩
  let S := univ.filter (fun x => ∀ y, f y = f x → y = x)
  have his : Set.InjOn f ↑S := by
    intro i hi j _ e
    exact ((mem_filter.mp hi).2 j e.symm).symm
  have sep : Witness.Separate f S := by
    intro i hi e
    obtain ⟨j,hj,he⟩ := mem_image.mp e
    exact hi (((mem_filter.mp hj).2 i he.symm).symm ▸ hj)
  have pairs : ∀ x, x ∉ S → ∃ y, x ≠ y ∧ f x = f y := by
    intro x hx
    by_contra! k
    exact hx (mem_filter.mpr ⟨mem_univ _,fun y e =>
      Classical.byContradiction (fun q => k y (Ne.symm q) e.symm)⟩)
  have hK : ∀ x, x ∉ S → f x = a ∨ f x = b := by
    intro x hx
    obtain ⟨y,h,k⟩ := pairs x hx
    exact two x y h k
  have ones := D.equal_one sep hf his pairs
    (fun _ hy => D.matching hf his hK hy) a
  apply sing
  intro x y h
  by_contra ne
  exact D.impossible sep hf his ne h
    (ones x (fun hx => ne (((mem_filter.mp hx).2 y h.symm).symm)))
    (ones y (fun hy => ne ((mem_filter.mp hy).2 x h)))
end TwoClasses
#print axioms TwoClasses.synchronization

