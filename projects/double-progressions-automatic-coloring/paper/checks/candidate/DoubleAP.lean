import Std
/-!
Double arithmetic progressions in a finite coloring.
The two seed arrays G,T are from C. Liu and C. Liu, Hexagon 2612.04047v1,
Appendix D, licensed under CC BY 4.0. We prove their auxiliary sequence avoids
all additive squares, then give the partition construction. Digit and address
tests use decide +kernel. The binary proof is independent.
-/
namespace DoubleAP
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
def G (i : Nat) : Nat := #[0, 0, 11, 11, 12, 12, 20, 20, 21, 21, 26, 26, 27, 27, 29, 29, 30, 30, 38, 38, 39, 39, 41, 41, 42, 42, 53, 53, 54, 54, 62, 62, 63, 63, 77, 77, 78, 78, 89, 89, 90, 90, 104, 104, 105, 105, 107, 107, 108, 108, 122, 122, 123, 123, 128, 128, 129, 129, 131, 131, 132, 132, 143, 143, 144, 144, 149, 149, 150][i]!
def T (i : Nat) : Nat := #[0, 2, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 82, 83, 85, 86, 88, 89, 90, 90, 90, 90, 90, 90, 90, 90][i]!
def H (x r : Nat) := G r + 15 * min (T r) (3*x)
def step (x r : Nat) : Fin 31 := ⟨(H x (r+1)-H x r)%31,by omega⟩

theorem digit : ∀ x : Fin 31, ∀ r : Fin 68,
    H x.val r.val + (step x.val r.val).val = H x.val (r.val+1) := by decide +kernel
theorem ends : ∀ x : Fin 31,
    H x.val 0 = 0 ∧ H x.val 68 = 150 + 45*x.val := by decide +kernel
theorem separate : ∀ i j : Fin 68, i.val ≠ j.val →
    (G i.val+G ((2*j.val+68-i.val)%68))%15 ≠ (2*G j.val)%15 := by decide +kernel
theorem clip_cases : ∀ r : Fin 68, T r.val = 0 ∨ T r.val = 90 ∨ T r.val % 3 ≠ 0 := by decide +kernel
def letter (n : Nat) : Fin 31 :=
  if _ : n = 0 then 30 else step (letter (n/68)).val (n%68)
termination_by n
decreasing_by omega
def P (n : Nat) : Nat :=
  if _ : n = 0 then 0 else
    150*(n/68) + 45*P (n/68) + H (letter (n/68)).val (n%68)
termination_by n
decreasing_by omega

theorem let_eq (n : Nat) :
    letter n = step (letter (n/68)).val (n%68) := by
  by_cases h : n = 0
  · subst n; decide +kernel
  · rw [letter, dite_eq_right h]

theorem row (n : Nat) :
    P n = 150*(n/68) + 45*P (n/68) + H (letter (n/68)).val (n%68) := by
  by_cases h : n = 0
  · subst n; decide +kernel
  · rw [P, dite_eq_right h]

theorem rise (n : Nat) : P (n+1) = P n + (letter n).val := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e1 := row (n+1)
    have e2 := row n
    have e3 := let_eq n
    have e4 := digit (letter (n/68)) ⟨n%68,by omega⟩
    change H (letter (n/68)).val (n%68) + (step (letter (n/68)).val (n%68)).val =
        H (letter (n/68)).val (n%68+1) at e4
    by_cases h : n%68 = 67
    · have d := ih (n/68) (by omega)
      rw [show (n+1)/68=n/68+1 by omega, show (n+1)%68=0 by omega, (ends _).1] at e1
      rw [show n%68+1=68 by omega,(ends _).2] at e4
      omega
    · rw [show (n+1)/68=n/68 by omega,show (n+1)%68=n%68+1 by omega] at e1
      omega

theorem same_digit (i j k : Nat) (ar : i+k=2*j) (e : P i+P k=2*P j) :
    i%68=j%68 ∧ j%68=k%68 := by
  have a := row i
  have b := row j
  have c := row k
  unfold H at a b c
  by_cases hij : i%68 = j%68
  · omega
  have z := separate ⟨i%68,by omega⟩ ⟨j%68,by omega⟩ hij
  have kk : (2*(j%68)+68-i%68)%68=k%68 := by omega
  change (G (i%68)+G ((2*(j%68)+68-i%68)%68))%15 ≠ (2*G (j%68))%15 at z
  rw [kk] at z
  omega

theorem branches (x y z : Fin 31) (r : Fin 68) (p q t : Nat)
    (h : 3*p+min (T r.val) (3*x.val) + 3*t+min (T r.val) (3*z.val) =
      2*(3*q+min (T r.val) (3*y.val))) :
    p+t=2*q ∨ (p+x.val)+(t+z.val)=2*(q+y.val) := by
  rcases clip_cases r with a|a|a
  · omega
  · omega
  · simp only [Nat.min_def] at h
    split at h <;> split at h <;> split at h <;> omega

theorem free (d : Nat) (hd : d>0) (i : Nat) : P i+P (i+2*d) ≠ 2*P (i+d) := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro h
    obtain ⟨e1,e2⟩ := same_digit i (i+d) (i+2*d) (by omega) h
    have a := row i
    have b := row (i+d)
    have c := row (i+2*d)
    have sm : d/68 < d := by omega
    have pd : d/68 > 0 := by omega
    let u := i/68
    let v := d/68
    have z1 : (i+d)/68=u+v := by unfold u v;omega
    have z2 : (i+2*d)/68=u+2*v := by unfold u v;omega
    rw [← e1,z1] at b
    rw [← e2,← e1,z2] at c
    unfold H at a b c
    have pad := branches (letter u) (letter (u+v)) (letter (u+2*v)) ⟨i%68,by omega⟩
        (P u) (P (u+v)) (P (u+2*v)) (by dsimp only [u,v] at a b c ⊢;omega)
    rcases pad with q|q
    · exact ih v sm pd u q
    · rw [←rise,←rise,←rise] at q
      rw [show u+2*v+1=u+1+2*v by omega,show u+v+1=u+1+v by omega] at q
      exact ih v sm pd (u+1) q

abbrev GroupId := Fin 11
abbrev Hue := GroupId × Bool
-- Parallel translates of the transversal, in increasing address order.
def grp (r : Nat) : GroupId := (#[
  6, 9, 6, 7, 3, 7, 6, 3, 3, 0, 5, 0, 1, 5, 6, 6, 8, 6, 6, 10, 0, 4, 10, 0, 5, 0, 2, 10, 8, 2, 8, 10,
  7, 10, 7, 8, 4, 8, 7, 4, 4, 1, 6, 1, 2, 6, 7, 7, 9, 7, 7, 0, 1, 5, 0, 1, 6, 1, 3, 0, 9, 3, 9, 0,
  8, 0, 8, 9, 5, 9, 8, 5, 5, 2, 7, 2, 3, 7, 8, 8, 10, 8, 8, 1, 2, 6, 1, 2, 7, 2, 4, 1, 10, 4, 10, 1,
  9, 1, 9, 10, 6, 10, 9, 6, 6, 3, 8, 3, 4, 8, 9, 9, 0, 9, 9, 2, 3, 7, 2, 3, 8, 3, 5, 2, 0, 5, 0, 2,
  10, 2, 10, 0, 7, 0, 10, 7, 7, 4, 9, 4, 5, 9, 10, 10, 1, 10, 10, 3, 4, 8, 3, 4, 9, 4, 6, 3, 1, 6, 1, 3,
  0, 3, 0, 1, 8, 1, 0, 8, 8, 5, 10, 5, 6, 10, 0, 0, 2, 0, 0, 4, 5, 9, 4, 5, 10, 5, 7, 4, 2, 7, 2, 4,
  1, 4, 1, 2, 9, 2, 1, 9, 9, 6, 0, 6, 7, 0, 1, 1, 3, 1, 1, 5, 6, 10, 5, 6, 0, 6, 8, 5, 3, 8, 3, 5,
  2, 5, 2, 3, 10, 3, 2, 10, 10, 7, 1, 7, 8, 1, 2, 2, 4, 2, 2, 6, 7, 0, 6, 7, 1, 7, 9, 6, 4, 9, 4, 6,
  3, 6, 3, 4, 0, 4, 3, 0, 0, 8, 2, 8, 9, 2, 3, 3, 5, 3, 3, 7, 8, 1, 7, 8, 2, 8, 10, 7, 5, 10, 5, 7,
  4, 7, 4, 5, 1, 5, 4, 1, 1, 9, 3, 9, 10, 3, 4, 4, 6, 4, 4, 8, 9, 2, 8, 9, 3, 9, 0, 8, 6, 0, 6, 8,
  5, 8, 5, 6, 2, 6, 5, 2, 2, 10, 4, 10, 0, 4, 5, 5, 7, 5, 5, 9, 10, 3, 9, 10, 4, 10, 1, 9, 7, 1, 7, 9] : Array GroupId)[r]!

def seen (p : GroupId) : Nat → Nat
| 0 => 0
| r+1 => seen p r + if grp r=p then 1 else 0

theorem seen_end : ∀ p : GroupId, seen p 352=32 := by decide +kernel

def rep (r : Nat) : Nat := (#[160, 65, 162, 131, 260, 133, 166, 263, 264, 9, 202, 11, 332, 205, 174, 175, 112, 177, 178, 51, 20, 245, 54, 23, 216, 25, 314, 59, 124, 317, 126, 63] : Array Nat)[r]!
theorem rep_full : ∀ i : Fin 352, rep (i.val%32)<352 ∧
    (rep (i.val%32)+32*(grp i.val).val)%352=i.val := by decide +kernel
theorem rep_check : ∀ i j : Fin 32,
    (rep i.val + rep ((2*j.val+32-i.val)%32))%352=(2*rep j.val)%352 →
    i.val=j.val := by decide +kernel
theorem group_ap : ∀ i j : Fin 352, grp i.val=grp j.val →
    grp j.val=grp ((2*j.val+352-i.val)%352) → i.val=j.val := by
  intro i j h k
  let z : Fin 352 := ⟨(2*j.val+352-i.val)%352, by omega⟩
  change grp j.val=grp z.val at k
  obtain ⟨a,b⟩ := rep_full i
  obtain ⟨c,d⟩ := rep_full j
  obtain ⟨e,f⟩ := rep_full z
  rw [h] at b
  rw [← k] at f
  have hz : z.val=(2*j.val+352-i.val)%352 := rfl
  have hz' : (i.val+z.val)%352=(2*j.val)%352 := by omega
  have hs : z.val%32=(2*(j.val%32)+32-i.val%32)%32 := by omega
  have eq : i.val%32=j.val%32 := by
    apply rep_check ⟨i.val%32,by omega⟩ ⟨j.val%32,by omega⟩
    change (rep (i.val%32) + rep ((2*(j.val%32)+32-i.val%32)%32))%352=(2*rep (j.val%32))%352
    rw [←hs]
    omega
  rw [eq] at b
  exact b.symm.trans d
def paint (n r : Nat) : Hue := (grp r, decide (seen (grp r) r ≤ (letter n).val))
def color (x : Nat) : Hue := paint (x/352) (x%352)

-- Zero-based rank is the number of positions strictly before x with the given hue.
def rank {C : Type} [DecidableEq C] (f : Nat → C) (c : C) : Nat → Nat
| 0 => 0
| x+1 => rank f c x + if f x=c then 1 else 0

theorem rank_prefix (p : GroupId) (n r : Nat) (hr : r ≤ 352) :
    rank color (p,true) (352*n+r)=rank color (p,true) (352*n)+min (seen p r) ((letter n).val+1) ∧
    rank color (p,false) (352*n+r)+min (seen p r) ((letter n).val+1)
      =rank color (p,false) (352*n)+seen p r := by
  induction r with
  | zero => simp [seen]
  | succ r ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [←Nat.add_assoc,rank,rank]
    have e : color (352*n+r) = paint n r := by
      unfold color
      rw [show (352*n+r)/352 = n by omega,show (352*n+r)%352 = r by omega]
    rw [e,seen]
    unfold paint
    by_cases h : grp r=p
    · rw [h]
      by_cases k : seen p r ≤ (letter n).val <;> simp [k] <;> omega
    · simp [h]; omega

theorem rank_start (p : GroupId) (n : Nat) :
    rank color (p,true) (352*n) = P n + n ∧
    rank color (p,false) (352*n) + P n = 31*n := by
  induction n with
  | zero => simp [rank, show P 0 = 0 by decide +kernel]
  | succ n ih =>
    have pp := rank_prefix p n 352 (by omega)
    rw [seen_end, show 352*n+352=352*(n+1) by omega] at pp
    have rr := rise n
    omega

theorem rank_true (p : GroupId) (x : Nat) (h : color x=(p,true)) :
    rank color (p,true) x=P (x/352)+x/352+seen p (x%352) := by
  have pp := (rank_prefix p (x/352) (x%352) (by omega)).1
  rw [show 352*(x/352)+x%352=x by omega, (rank_start p (x/352)).1] at pp
  simp [color,paint] at h
  rw [h.1] at h
  omega

theorem rank_false (p : GroupId) (x : Nat) (h : color x=(p,false)) :
    rank color (p,false) x+P (x/352+1)+1=31*(x/352)+seen p (x%352) := by
  have pp := (rank_prefix p (x/352) (x%352) (by omega)).2
  rw [show 352*(x/352)+x%352=x by omega] at pp
  have base := (rank_start p (x/352)).2
  have rr := rise (x/352)
  simp [color,paint] at h
  rw [h.1] at h
  omega

theorem equal_address (x d : Nat)
    (f : color x = color (x+d)) (g : color (x+d) = color (x+2*d)) :
    (x+d)%352=x%352 ∧ (x+2*d)%352=x%352 := by
  have h := congrArg Prod.fst f
  have k := congrArg Prod.fst g
  change grp (x%352) = grp ((x+d)%352) at h
  change grp ((x+d)%352) = grp ((x+2*d)%352) at k
  have z : x%352=(x+d)%352 :=
    group_ap ⟨x%352,by omega⟩ ⟨(x+d)%352,by omega⟩ h (by
      change grp ((x+d)%352)=grp ((2*((x+d)%352)+352-x%352)%352)
      rw [show (2*((x+d)%352)+352-x%352)%352=(x+2*d)%352 by omega]
      exact k)
  omega

def Avoids {C : Type} [DecidableEq C] (f : Nat → C) : Prop :=
  ∀ (x d : Nat), 0<d → f x=f (x+d) → f (x+d)=f (x+2*d) →
    rank f (f x) x + rank f (f x) (x+2*d) ≠ 2 * rank f (f x) (x+d)

theorem avoids_double_three : Avoids color := by
  intro x d hd f g
  obtain ⟨e1,e2⟩ := equal_address x d f g
  have u : (x+d)/352=x/352+d/352 := by omega
  have v : (x+2*d)/352=x/352+2*(d/352) := by omega
  have dd : d/352>0 := by omega
  obtain ⟨p,b,h⟩ : ∃ p b, color x=(p,b) := ⟨_,_,rfl⟩
  rw [h]
  cases b with
  | true =>
    have a := rank_true p x h
    have b := rank_true p (x+d) (f.symm.trans h)
    have c := rank_true p (x+2*d) (g.symm.trans (f.symm.trans h))
    rw [u,e1] at b
    rw [v,e2] at c
    have nt := free (d/352) dd (x/352)
    omega
  | false =>
    have a := rank_false p x h
    have b := rank_false p (x+d) (f.symm.trans h)
    have c := rank_false p (x+2*d) (g.symm.trans (f.symm.trans h))
    rw [u,e1,show x/352+d/352+1=x/352+1+d/352 by omega] at b
    rw [v,e2,show x/352+2*(d/352)+1=x/352+1+2*(d/352) by omega] at c
    have nt := free (d/352) dd (x/352+1)
    omega

theorem brown_jungic_poelstra_negative : ∃ f : Nat → Fin 11 × Bool, Avoids f :=
  ⟨color,avoids_double_three⟩

#print axioms brown_jungic_poelstra_negative

/- A separate binary morphism for the 4-term question. -/
namespace Binary

def child (x : Bool) (r : Nat) : Bool :=
  if x then #[true,true,false,false,true,true,true,false,true][r]!
  else #[false,true,false,false,false,true,true,false,false][r]!

def bit (n : Nat) : Bool :=
  if _ : n=0 then false else child (bit (n/9)) (n%9)
termination_by n
decreasing_by omega

theorem bit_def (n : Nat) : bit n=child (bit (n/9)) (n%9) := by
  by_cases h : n=0
  · subst n; decide +kernel
  · rw [bit,dite_eq_right h]

abbrev U (x : Bool) := rank (child x) true
abbrev W := rank bit true

theorem column : ∀ x : Bool, U x 9=3+3*(if x then 1 else 0) := by decide +kernel

-- Four child symbols agree, and four prefix ranks are in progression modulo three.
-- The only possibilities have constant addresses and constant parent symbols.
theorem signature : ∀ i j : Fin 9, ∀ x y z w : Bool,
    let a := i.val
    let b := (i.val+j.val)%9
    let c := (i.val+2*j.val)%9
    let d := (i.val+3*j.val)%9
    child x a=child y b → child y b=child z c → child z c=child w d →
    (U x a+U z c)%3=(2*U y b)%3 → (U y b+U w d)%3=(2*U z c)%3 →
    j.val=0 ∧ x=y ∧ y=z ∧ z=w := by decide +kernel

theorem partial_rank (n r : Nat) (hr : r ≤ 9) : W (9*n+r)=W (9*n)+U (bit n) r := by
  unfold W U
  induction r with
  | zero => simp [rank]
  | succ r ih =>
    have h := bit_def (9*n+r)
    rw [show (9*n+r)/9=n by omega,show (9*n+r)%9=r by omega] at h
    rw [←Nat.add_assoc,rank,ih (by omega),h,rank,Nat.add_assoc]

theorem at_start (n : Nat) : W (9*n)=3*n+3*W n := by
  induction n with
  | zero => simp [W,rank]
  | succ n ih =>
    rw [show 9*(n+1)=9*n+9 by omega,partial_rank n 9 (by omega),column,ih]
    unfold W
    rw [rank]
    omega

theorem count_eq (x : Nat) :
    W x=3*(x/9)+3*W (x/9)+U (bit (x/9)) (x%9) := by
  have h := partial_rank (x/9) (x%9) (by omega)
  rw [at_start,show 9*(x/9)+x%9=x by omega] at h
  exact h

theorem avoids_ones (d : Nat) (hd : d>0) (x : Nat)
    (a : bit x=bit (x+d)) (b : bit (x+d)=bit (x+2*d)) (c : bit (x+2*d)=bit (x+3*d))
    (e : W x+W (x+2*d)=2*W (x+d)) (f : W (x+d)+W (x+3*d)=2*W (x+2*d)) : False := by
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    have pa:= count_eq x
    have pb:= count_eq (x+d)
    have pc:= count_eq (x+2*d)
    have pf:= count_eq (x+3*d)
    have sig := signature ⟨x%9,by omega⟩ ⟨d%9,by omega⟩
       (bit (x/9)) (bit ((x+d)/9)) (bit ((x+2*d)/9)) (bit ((x+3*d)/9))
    dsimp only at sig
    rw [show (x%9+d%9)%9=(x+d)%9 by omega,
        show (x%9+2*(d%9))%9=(x+2*d)%9 by omega,
        show (x%9+3*(d%9))%9=(x+3*d)%9 by omega,
        ← bit_def,← bit_def,← bit_def,← bit_def] at sig
    obtain ⟨dd,h,k,t⟩ := sig a b c (by omega) (by omega)
    rw [←h,show (x+d)%9=x%9 by omega] at pb
    rw [←k,←h,show (x+2*d)%9=x%9 by omega] at pc
    rw [←t,←k,←h,show (x+3*d)%9=x%9 by omega] at pf
    have q1 : (x+d)/9=x/9+d/9 := by omega
    have q2 : (x+2*d)/9=x/9+2*(d/9) := by omega
    have q3 : (x+3*d)/9=x/9+3*(d/9) := by omega
    rw [q1] at pb h k
    rw [q2] at pc k t
    rw [q3] at pf t
    exact ih (d/9) (by omega) (by omega) (x/9) h k t (by omega) (by omega)

theorem complement (x : Nat) : rank bit false x+W x=x := by
  unfold W
  induction x with
  | zero => simp [rank]
  | succ x ih =>
    rw [rank,rank]
    cases bit x <;> simp <;> omega

def AvoidsFour (f : Nat → Bool) : Prop :=
  ∀ (x d : Nat), 0<d → f x=f (x+d) → f (x+d)=f (x+2*d) → f (x+2*d)=f (x+3*d) →
    rank f (f x) x + rank f (f x) (x+2*d) = 2 * rank f (f x) (x+d) →
    rank f (f x) (x+d) + rank f (f x) (x+3*d) ≠ 2 * rank f (f x) (x+2*d)

theorem avoids_double_four : AvoidsFour bit := by
  intro x d hd a b c e f
  cases hx : bit x with
  | false =>
    rw [hx] at e f
    have pa := complement x
    have pb := complement (x+d)
    have pc := complement (x+2*d)
    have pd := complement (x+3*d)
    exact avoids_ones d hd x a b c (by omega) (by omega)
  | true =>
    rw [hx] at e f
    exact avoids_ones d hd x a b c e f

theorem binary_clause : ∃ f : Nat → Bool, AvoidsFour f := ⟨bit,avoids_double_four⟩
#print axioms binary_clause
end Binary
end DoubleAP
