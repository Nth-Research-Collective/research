import Reachable
import Mathlib.Computability.Primrec.List

namespace QueueComputability

open Challenge

/-- Encode a service by its three fields without changing its semantics. -/
def serviceEquiv : Service ≃ ℕ × Job × ℕ where
  toFun a := (a.station, a.job, a.remaining)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance : Primcodable Service := Primcodable.ofEquiv _ serviceEquiv

/-- Encode the complete state, including the order of both queues. -/
def stateEquiv : State ≃ ℕ × List Job × List Service where
  toFun x := (x.phase, x.waiting, x.serving)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance : Primcodable State := Primcodable.ofEquiv _ stateEquiv

theorem serviceFields_primrec : Primrec serviceEquiv := Primrec.of_equiv

theorem serviceMk_primrec : Primrec serviceEquiv.symm := Primrec.of_equiv_symm

theorem stateFields_primrec : Primrec stateEquiv := Primrec.of_equiv

theorem stateMk_primrec : Primrec stateEquiv.symm := Primrec.of_equiv_symm

theorem serviceStation_primrec : Primrec Service.station :=
  Primrec.fst.comp serviceFields_primrec

theorem serviceJob_primrec : Primrec Service.job :=
  Primrec.fst.comp (Primrec.snd.comp serviceFields_primrec)

theorem statePhase_primrec : Primrec State.phase := Primrec.fst.comp stateFields_primrec

theorem stateWaiting_primrec : Primrec State.waiting :=
  Primrec.fst.comp (Primrec.snd.comp stateFields_primrec)

theorem stateServing_primrec : Primrec State.serving :=
  Primrec.snd.comp (Primrec.snd.comp stateFields_primrec)

theorem remaining_primrec : Primrec Service.remaining :=
  Primrec.snd.comp (Primrec.snd.comp serviceFields_primrec)

theorem decrementService_primrec : Primrec
    (fun a : Service => { a with remaining := a.remaining - 1 }) := by
  have hfields : Primrec (fun a : Service => (a.station, a.job, a.remaining - 1)) :=
    (Primrec.fst.comp serviceFields_primrec).pair
      ((Primrec.fst.comp (Primrec.snd.comp serviceFields_primrec)).pair
        (Primrec.nat_sub.comp remaining_primrec (Primrec.const 1)))
  exact serviceMk_primrec.comp hfields

/-- The ongoing-service part of the frozen transition is primitive recursive. -/
theorem ongoing_primrec : Primrec (fun serving : List Service =>
    (serving.filter (fun a => 1 < a.remaining)).map
      (fun a => { a with remaining := a.remaining - 1 })) := by
  have hp : PrimrecPred (fun a : Service => 1 < a.remaining) :=
    Primrec.nat_lt.comp (Primrec.const 1) remaining_primrec
  exact Primrec.list_map (Primrec.listFilter hp) (decrementService_primrec.comp Primrec.snd).to₂

/-- The network clock period is primitive recursive. -/
theorem period_primrec : Primrec Network.period := by
  exact Primrec.nat_mul.comp (Primrec.const 18) Primrec.fst

/-- Class lookup is primitive recursive, including the default for bad indices. -/
theorem classLookup_primrec :
    Primrec₂ (fun (N : Network) (c : ℕ) => (N.2.1[c]?).getD (0, 0)) := by
  exact (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
    (Primrec.const (0, 0)))

theorem station_primrec : Primrec₂ Network.station :=
  (Primrec.fst.comp classLookup_primrec)

theorem service_primrec : Primrec₂ Network.service :=
  (Primrec.snd.comp classLookup_primrec)

/-- Membership in a list of station numbers is primitive recursive. -/
theorem stationAny_primrec :
    Primrec₂ (fun (l : List ℕ) (a : ℕ) => l.any (fun b => a == b)) := by
  have h : PrimrecRel (fun (l : List ℕ) (a : ℕ) => ∃ b ∈ l, b = a) :=
    Primrec.eq.exists_mem_list
  apply h.decide.of_eq
  intro l a
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor <;> rintro ⟨b, hb, he⟩ <;> exact ⟨b, hb, he.symm⟩

def dedupStep (seen : List ℕ) (a : ℕ) : List ℕ :=
  if seen.any (fun b => a == b) then seen else a :: seen

theorem dedupStep_primrec : Primrec₂ dedupStep := by
  apply (Primrec.cond stationAny_primrec Primrec.fst
    (Primrec.list_cons.comp Primrec.snd Primrec.fst)).to₂.of_eq
  intro l a
  cases h : l.any (fun b => a == b) <;> simp [dedupStep, h]

theorem dedupLoop_eq_fold (l seen : List ℕ) :
    List.eraseDupsBy.loop (fun a b : ℕ => a == b) l seen =
      (l.foldl dedupStep seen).reverse := by
  induction l generalizing seen with
  | nil => rfl
  | cons a l ih =>
    simp only [List.eraseDupsBy.loop, List.foldl_cons, dedupStep]
    cases h : seen.any (fun b => a == b) <;> simp [ih]

/-- Duplicate removal preserves first occurrence and is primitive recursive. -/
theorem eraseDups_primrec : Primrec (fun l : List ℕ => l.eraseDups) := by
  have hf : Primrec (fun l : List ℕ => l.foldl dedupStep []) :=
    Primrec.list_foldl Primrec.id (Primrec.const [])
      (dedupStep_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
        (Primrec.snd.comp₂ Primrec₂.right))
  apply (Primrec.list_reverse.comp hf).of_eq
  intro l
  exact (dedupLoop_eq_fold l []).symm

theorem stations_primrec : Primrec Network.stations := by
  have hm : Primrec (fun N : Network => N.2.1.map Prod.fst) :=
    Primrec.list_map (Primrec.fst.comp Primrec.snd)
      ((Primrec.fst.comp Primrec.snd).to₂)
  exact eraseDups_primrec.comp hm

/-- Finding the first match in a list is primitive recursive. -/
theorem listFind_primrec {α β : Type} [Primcodable α] [Primcodable β]
    (p : α → β → Bool) (hp : Primrec₂ p) :
    Primrec₂ (fun (a : α) (l : List β) => l.find? (p a)) := by
  have hi : Primrec (fun z : α × List β => z.2.findIdx (p z.1)) :=
    Primrec.list_findIdx Primrec.snd
      (hp.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
  have hf := Primrec.list_getElem?.comp Primrec.snd hi
  apply hf.to₂.of_eq
  intro a l
  exact List.find?_eq_getElem?_findIdx.symm

theorem listAny_primrec {α β : Type} [Primcodable α] [Primcodable β]
    (p : α → β → Bool) (hp : Primrec₂ p) :
    Primrec₂ (fun (a : α) (l : List β) => l.any (p a)) := by
  apply (Primrec.option_isSome.comp₂ (listFind_primrec p hp)).of_eq
  intro a l
  rw [Bool.eq_iff_iff]
  simp only [List.find?_isSome, List.any_eq_true]

/-- A parameterized Boolean test over every list element is primitive recursive. -/
theorem listAll_primrec {α β : Type} [Primcodable α] [Primcodable β]
    (p : α → β → Bool) (hp : Primrec₂ p) :
    Primrec₂ (fun (a : α) (l : List β) => l.all (p a)) := by
  have hr : PrimrecRel (fun (b : β) (a : α) => p a b = true) :=
    Primrec.eq.comp (hp.comp Primrec.snd Primrec.fst) (Primrec.const true)
  apply hr.forall_mem_list.decide.swap.of_eq
  intro a l
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.all_eq_true]

/-- Erasing the first equal list element is primitive recursive. -/
theorem listErase_primrec {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (l : List α) (a : α) => l.erase a) := by
  let idx : List α × α → ℕ := fun p => p.1.idxOf p.2
  have hi : Primrec idx := Primrec.list_idxOf.comp Primrec.snd Primrec.fst
  have hf : Primrec (fun p : List α × α =>
      p.1.take (idx p) ++ p.1.drop (idx p + 1)) :=
    Primrec.list_append.comp (Primrec.list_take.comp hi Primrec.fst)
      (Primrec.list_drop.comp (Primrec.succ.comp hi) Primrec.fst)
  apply hf.to₂.of_eq
  intro l a
  rw [List.erase_eq_eraseIdx_of_idxOf rfl, List.eraseIdx_eq_take_drop_succ]

theorem jobErase_primrec : Primrec₂ (fun (l : List Job) (a : Job) => l.erase a) := by
  apply (listErase_primrec (α := Job)).of_eq
  intro l a
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.erase_cons, beq_iff_eq, ih]

theorem listSum_primrec : Primrec (fun l : List ℕ => l.sum) := by
  have h := Primrec.list_foldr (Primrec.id : Primrec (fun l : List ℕ => l))
    (Primrec.const 0) (Primrec.nat_add.comp₂
      (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
  exact h.of_eq (fun _ => List.sum_eq_foldr.symm)

theorem routeWork_primrec : Primrec₂ (fun (ns : Network × ℕ) (route : Job) =>
    (route.map fun c => if ns.1.station c == ns.2 then ns.1.service c else 0).sum) := by
  have hstation : Primrec (fun p : (Network × ℕ) × ℕ => p.1.1.station p.2) :=
    station_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hservice : Primrec (fun p : (Network × ℕ) × ℕ => p.1.1.service p.2) :=
    service_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hp : PrimrecPred (fun p : (Network × ℕ) × ℕ => p.1.1.station p.2 = p.1.2) :=
    Primrec.eq.comp hstation (Primrec.snd.comp Primrec.fst)
  have hitem : Primrec₂ (fun (ns : Network × ℕ) (c : ℕ) =>
      if ns.1.station c == ns.2 then ns.1.service c else 0) := by
    apply (Primrec.ite hp hservice (Primrec.const 0)).to₂.of_eq
    intro ns c
    simp only [beq_iff_eq]
  have hm := Primrec.list_map Primrec.snd
    (hitem.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
  exact (listSum_primrec.comp hm).to₂

theorem work_primrec : Primrec₂ Network.work := by
  have hm : Primrec (fun p : Network × ℕ => p.1.2.2.map fun stream =>
      (stream.2.map fun c => if p.1.station c == p.2 then p.1.service c else 0).sum) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (routeWork_primrec.comp₂ Primrec₂.left (Primrec.snd.comp₂ Primrec₂.right))
  exact (listSum_primrec.comp hm).to₂

/-- The complete frozen admissibility check is primitive recursive. -/
theorem admissible_primrec : Primrec Network.admissible := by
  have hscale : Primrec (fun N : Network => decide (0 < N.1)) :=
    Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.fst
  have hclasses : Primrec (fun N : Network => N.2.1) := Primrec.fst.comp Primrec.snd
  have hstreams : Primrec (fun N : Network => N.2.2) := Primrec.snd.comp Primrec.snd
  have hc : Primrec₂ (fun (_ : Network) (c : ℕ × ℕ) => decide (0 < c.2)) :=
    Primrec.nat_lt.decide.comp₂ (Primrec.const 0).to₂
      (Primrec.snd.comp₂ Primrec₂.right)
  have hallc : Primrec (fun N : Network => N.2.1.all (fun c => 0 < c.2)) :=
    (listAll_primrec _ hc).comp Primrec.id hclasses
  have hlen : Primrec (fun N : Network => N.2.1.length) := Primrec.list_length.comp hclasses
  have hroute : Primrec₂ (fun (N : Network) (c : ℕ) => decide (c < N.2.1.length)) :=
    Primrec.nat_lt.decide.comp₂ Primrec₂.right (hlen.comp₂ Primrec₂.left)
  have hisempty : Primrec (fun l : Job => l.isEmpty) := by
    apply (Primrec.beq.comp Primrec.list_length (Primrec.const 0)).of_eq
    intro l
    cases l <;> rfl
  have htime : Primrec (fun p : Network × (ℕ × Job) => decide (p.2.1 < p.1.period)) :=
    Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd) (period_primrec.comp Primrec.fst)
  have hnonempty : Primrec (fun p : Network × (ℕ × Job) => !p.2.2.isEmpty) :=
    Primrec.not.comp (hisempty.comp (Primrec.snd.comp Primrec.snd))
  have hvalidroute : Primrec (fun p : Network × (ℕ × Job) =>
      p.2.2.all (fun c => c < p.1.2.1.length)) :=
    (listAll_primrec _ hroute).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hs : Primrec₂ (fun (N : Network) (s : ℕ × Job) =>
      (s.1 < N.period && !s.2.isEmpty && s.2.all (· < N.2.1.length))) :=
    (Primrec.and.comp (Primrec.and.comp htime hnonempty) hvalidroute).to₂
  have halls : Primrec (fun N : Network => N.2.2.all (fun (t, route) =>
      t < N.period && !route.isEmpty && route.all (· < N.2.1.length))) :=
    (listAll_primrec _ hs).comp Primrec.id hstreams
  have hw : Primrec (fun p : Network × ℕ => 100 * p.1.work p.2) :=
    Primrec.nat_mul.comp (Primrec.const 100) work_primrec
  have hp : Primrec (fun p : Network × ℕ => 89 * p.1.period) :=
    Primrec.nat_mul.comp (Primrec.const 89) (period_primrec.comp Primrec.fst)
  have hl : Primrec₂ (fun (N : Network) (s : ℕ) => decide (100 * N.work s ≤ 89 * N.period)) :=
    (Primrec.nat_le.decide.comp hw hp).to₂
  have halll : Primrec (fun N : Network =>
      N.stations.all (fun s => 100 * N.work s ≤ 89 * N.period)) :=
    (listAll_primrec _ hl).comp Primrec.id stations_primrec
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hscale hallc) halls) halll

def chooseBetter (best : Option (ℕ × Job)) (candidate : ℕ × Job) : Option (ℕ × Job) :=
  match best with
  | none => some candidate
  | some (d, _) => if candidate.1 < d then some candidate else best

theorem chooseBetter_primrec : Primrec₂ chooseBetter := by
  let Z := Option (ℕ × Job) × (ℕ × Job)
  have hp : PrimrecPred (fun z : Z × (ℕ × Job) => z.1.2.1 < z.2.1) :=
    Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  have ht : Primrec (fun z : Z × (ℕ × Job) => some z.1.2) :=
    Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)
  have hf : Primrec (fun z : Z × (ℕ × Job) => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hh : Primrec₂ (fun (z : Z) (prior : ℕ × Job) =>
      if z.2.1 < prior.1 then some z.2 else z.1) := (Primrec.ite hp ht hf).to₂
  have h := Primrec.option_casesOn (Primrec.fst : Primrec (fun z : Z => z.1))
    (Primrec.option_some.comp Primrec.snd) hh
  apply h.to₂.of_eq
  intro best candidate
  cases best with
  | none => rfl
  | some prior => cases prior; rfl

def admitChoice (ns : Network × ℕ) (bj : Option (ℕ × Job) × Job) : Option (ℕ × Job) :=
  match bj.2 with
  | [] => bj.1
  | c :: tail =>
    if ns.1.station c = ns.2 then chooseBetter bj.1 (c, c :: tail) else bj.1

theorem admitChoice_primrec : Primrec₂ admitChoice := by
  let Z := (Network × ℕ) × (Option (ℕ × Job) × Job)
  let Y := Z × (ℕ × Job)
  have hbest : Primrec (fun y : Y => y.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hclass : Primrec (fun y : Y => y.2.1) := Primrec.fst.comp Primrec.snd
  have hjob : Primrec (fun y : Y => y.2.1 :: y.2.2) :=
    Primrec.list_cons.comp hclass (Primrec.snd.comp Primrec.snd)
  have hcand : Primrec (fun y : Y => (y.2.1, y.2.1 :: y.2.2)) := hclass.pair hjob
  have hstation : Primrec (fun y : Y => y.1.1.1.station y.2.1) :=
    station_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hclass
  have hp : PrimrecPred (fun y : Y => y.1.1.1.station y.2.1 = y.1.1.2) :=
    Primrec.eq.comp hstation (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hbranch : Primrec₂ (fun (z : Z) (q : ℕ × Job) =>
      if z.1.1.station q.1 = z.1.2 then chooseBetter z.2.1 (q.1, q.1 :: q.2)
      else z.2.1) :=
    (Primrec.ite hp (chooseBetter_primrec.comp hbest hcand) hbest).to₂
  have h := Primrec.list_casesOn
    (Primrec.snd.comp Primrec.snd : Primrec (fun z : Z => z.2.2))
    (Primrec.fst.comp Primrec.snd) hbranch
  apply h.to₂.of_eq
  intro ns bj
  rcases bj with ⟨best, job⟩
  cases job <;> rfl

/-- The priority selection fold in the frozen model is primitive recursive. -/
theorem admit_primrec : Primrec₂ (fun (ns : Network × ℕ) (w : List Job) =>
    admit ns.1 ns.2 w) := by
  have h := Primrec.list_foldl
    (Primrec.snd : Primrec (fun p : (Network × ℕ) × List Job => p.2))
    (Primrec.const (none : Option (ℕ × Job)))
    (admitChoice_primrec.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
  apply h.to₂.of_eq
  intro ns w
  unfold admit
  congr 1
  funext best job
  cases job with
  | nil => rfl
  | cons c rest =>
    simp only [admitChoice]
    split
    · cases best with
      | none => rfl
      | some v => cases v; rfl
    · rfl

abbrev Queues := List Job × List Service
abbrev DispatchInput := Network × (Queues × ℕ)

def dispatchChoice (z : DispatchInput) : Queues :=
  let N := z.1
  let w := z.2.1.1
  let a := z.2.1.2
  let s := z.2.2
  if a.any (fun x => x.station == s) then (w, a)
  else match admit N s w with
  | none => (w, a)
  | some (c, job) => (w.erase job, a ++ [⟨s, job, N.service c⟩])

set_option maxHeartbeats 1000000 in
theorem dispatchChoice_primrec : Primrec dispatchChoice := by
  let Z := DispatchInput
  let Y := Z × (ℕ × Job)
  have hN : Primrec (fun z : Z => z.1) := Primrec.fst
  have hq : Primrec (fun z : Z => z.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun z : Z => z.2.1.1) := Primrec.fst.comp hq
  have ha : Primrec (fun z : Z => z.2.1.2) := Primrec.snd.comp hq
  have hs : Primrec (fun z : Z => z.2.2) := Primrec.snd.comp Primrec.snd
  have hp : Primrec₂ (fun (s : ℕ) (a : Service) => a.station == s) :=
    (Primrec.beq.comp (Primrec.fst.comp (serviceFields_primrec.comp Primrec.snd))
      Primrec.fst).to₂
  have hbusy : Primrec (fun z : Z => z.2.1.2.any (fun a => a.station == z.2.2)) :=
    (listAny_primrec _ hp).comp hs ha
  have hadmit : Primrec (fun z : Z => admit z.1 z.2.2 z.2.1.1) :=
    admit_primrec.comp (hN.pair hs) hw
  have hY_N : Primrec (fun y : Y => y.1.1) := hN.comp Primrec.fst
  have hY_w : Primrec (fun y : Y => y.1.2.1.1) := hw.comp Primrec.fst
  have hY_a : Primrec (fun y : Y => y.1.2.1.2) := ha.comp Primrec.fst
  have hY_s : Primrec (fun y : Y => y.1.2.2) := hs.comp Primrec.fst
  have hY_c : Primrec (fun y : Y => y.2.1) := Primrec.fst.comp Primrec.snd
  have hY_j : Primrec (fun y : Y => y.2.2) := Primrec.snd.comp Primrec.snd
  have hnew : Primrec (fun y : Y => (⟨y.1.2.2, y.2.2, y.1.1.service y.2.1⟩ : Service)) :=
    serviceMk_primrec.comp (hY_s.pair (hY_j.pair (service_primrec.comp hY_N hY_c)))
  have hstart : Primrec₂ (fun (z : Z) (v : ℕ × Job) =>
      (z.2.1.1.erase v.2, z.2.1.2 ++ [⟨z.2.2, v.2, z.1.service v.1⟩])) :=
    ((jobErase_primrec.comp hY_w hY_j).pair
      (Primrec.list_append.comp hY_a (Primrec.list_cons.comp hnew (Primrec.const [])))).to₂
  have hop : Primrec (fun z : Z => match admit z.1 z.2.2 z.2.1.1 with
      | none => z.2.1
      | some v => (z.2.1.1.erase v.2, z.2.1.2 ++
          ([⟨z.2.2, v.2, z.1.service v.1⟩] : List Service))) := by
    apply (Primrec.option_casesOn hadmit hq hstart).of_eq
    intro z
    cases h : admit z.1 z.2.2 z.2.1.1 with
    | none => rfl
    | some v => cases v; rfl
  apply (Primrec.cond hbusy hq hop).of_eq
  intro z
  cases h : z.2.1.2.any (fun a => a.station == z.2.2) with
  | true => simp [dispatchChoice, h]
  | false =>
    simp only [dispatchChoice, h, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
    cases hc : admit z.1 z.2.2 z.2.1.1 with
    | none => rfl
    | some v => cases v; rfl

/-- The complete station dispatch fold is primitive recursive. -/
theorem dispatch_primrec : Primrec₂ (fun (N : Network) (q : Queues) =>
    dispatch N q.1 q.2) := by
  have hstep : Primrec₂ (fun (p : Network × Queues) (v : Queues × ℕ) =>
      dispatchChoice (p.1, v)) :=
    (dispatchChoice_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  have h := Primrec.list_foldl (stations_primrec.comp Primrec.fst)
    (Primrec.snd : Primrec (fun p : Network × Queues => p.2))
    hstep
  apply h.to₂.of_eq
  intro N q
  rfl

def routeFrom (x : State) (s : ℕ) : Option Job := do
  let a ← x.serving.find? (fun a => a.station == s && a.remaining == 1)
  if a.job.tail.isEmpty then none else some a.job.tail

theorem routeFrom_primrec : Primrec₂ routeFrom := by
  have hp : Primrec₂ (fun (s : ℕ) (a : Service) => a.station == s && a.remaining == 1) :=
    (Primrec.and.comp
      (Primrec.beq.comp (serviceStation_primrec.comp Primrec.snd) Primrec.fst)
      (Primrec.beq.comp (remaining_primrec.comp Primrec.snd) (Primrec.const 1))).to₂
  have hfind : Primrec (fun p : State × ℕ =>
      p.1.serving.find? (fun a => a.station == p.2 && a.remaining == 1)) :=
    (listFind_primrec _ hp).comp Primrec.snd (stateServing_primrec.comp Primrec.fst)
  have hj : Primrec (fun a : Service => a.job.tail) :=
    Primrec.list_tail.comp serviceJob_primrec
  have he : PrimrecPred (fun a : Service => a.job.tail = []) :=
    Primrec.eq.comp hj (Primrec.const [])
  have hresult : Primrec (fun a : Service =>
      if a.job.tail.isEmpty then none else some a.job.tail) := by
    apply (Primrec.ite he (Primrec.const none) (Primrec.option_some.comp hj)).of_eq
    intro a
    cases a.job.tail <;> rfl
  exact (Primrec.option_bind hfind (hresult.comp Primrec.snd).to₂).to₂

theorem routed_primrec : Primrec₂ (fun (N : Network) (x : State) =>
    N.stations.filterMap (routeFrom x)) := by
  exact (Primrec.listFilterMap (stations_primrec.comp Primrec.fst)
    (routeFrom_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂

theorem external_primrec : Primrec₂ (fun (N : Network) (phase : ℕ) =>
    (N.2.2.filter (fun stream => stream.1 == phase)).map Prod.snd) := by
  have hr : PrimrecRel (fun (stream : ℕ × Job) (phase : ℕ) => stream.1 = phase) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hf : Primrec (fun p : Network × ℕ =>
      p.1.2.2.filter (fun stream => stream.1 == p.2)) := by
    have h : Primrec (fun p : Network × ℕ =>
        p.1.2.2.filter (fun stream => stream.1 = p.2)) :=
      hr.listFilter.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    apply h.of_eq
    intro p
    apply List.filter_congr
    intro stream _
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, beq_iff_eq]
  exact (Primrec.list_map hf (Primrec.snd.comp Primrec.snd).to₂).to₂

def preQueues (N : Network) (order : EventOrder) (x : State) : Queues :=
  let ongoing := (x.serving.filter (fun a => 1 < a.remaining)).map
    (fun a => { a with remaining := a.remaining - 1 })
  match order with
  | .arrivalsFirst => (x.waiting, ongoing)
  | .oldWaitersFirst => dispatch N x.waiting ongoing

theorem preQueues_primrec (order : EventOrder) : Primrec₂ (fun N x => preQueues N order x) := by
  have hw : Primrec (fun p : Network × State => p.2.waiting) :=
    stateWaiting_primrec.comp Primrec.snd
  have ho : Primrec (fun p : Network × State =>
      (p.2.serving.filter (fun a => 1 < a.remaining)).map
        (fun a => { a with remaining := a.remaining - 1 })) :=
    ongoing_primrec.comp (stateServing_primrec.comp Primrec.snd)
  cases order with
  | arrivalsFirst => exact (hw.pair ho).to₂
  | oldWaitersFirst => exact (dispatch_primrec.comp Primrec.fst (hw.pair ho)).to₂

def queuesBeforeFinal (N : Network) (order : EventOrder) (x : State) : Queues :=
  ((preQueues N order x).1 ++ N.stations.filterMap (routeFrom x) ++
    (N.2.2.filter (fun stream => stream.1 == x.phase)).map Prod.snd,
    (preQueues N order x).2)

/-- The frozen transition is primitive recursive for each event order. -/
theorem step_primrec (order : EventOrder) : Primrec₂ (fun N x => step N order x) := by
  let Z := Network × State
  have hN : Primrec (fun p : Z => p.1) := Primrec.fst
  have hx : Primrec (fun p : Z => p.2) := Primrec.snd
  have hphase : Primrec (fun p : Z => p.2.phase) := statePhase_primrec.comp hx
  have hpre : Primrec (fun p : Z => preQueues p.1 order p.2) := preQueues_primrec order
  have hrouted : Primrec (fun p : Z => p.1.stations.filterMap (routeFrom p.2)) := routed_primrec
  have hexternal : Primrec (fun p : Z =>
      (p.1.2.2.filter (fun stream => stream.1 == p.2.phase)).map Prod.snd) :=
    external_primrec.comp hN hphase
  have hwaiting : Primrec (fun p : Z =>
      (preQueues p.1 order p.2).1 ++ p.1.stations.filterMap (routeFrom p.2) ++
        (p.1.2.2.filter (fun stream => stream.1 == p.2.phase)).map Prod.snd) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.fst.comp hpre) hrouted) hexternal
  have hqueue : Primrec (fun p : Z => queuesBeforeFinal p.1 order p.2) :=
    hwaiting.pair (Primrec.snd.comp hpre)
  have hdispatch : Primrec (fun p : Z => dispatch p.1
      (queuesBeforeFinal p.1 order p.2).1 (queuesBeforeFinal p.1 order p.2).2) := by
    exact dispatch_primrec.comp hN hqueue
  have hclock : Primrec (fun p : Z => (p.2.phase + 1) % p.1.period) :=
    Primrec.nat_mod.comp (Primrec.succ.comp hphase) (period_primrec.comp hN)
  have hstate := stateMk_primrec.comp
    (hclock.pair ((Primrec.fst.comp hdispatch).pair (Primrec.snd.comp hdispatch)))
  exact hstate.to₂.of_eq (fun N x => by cases order <;> rfl)

/-- An unbounded search over a total computable Boolean test is r.e. -/
theorem exists_computable_bool_re {α : Type} [Primcodable α]
    (test : α → ℕ → Bool) (htest : Computable₂ test) :
    REPred (fun a => ∃ n, test a n = true) := by
  have hp : Partrec (fun a => Nat.rfind (fun n => Part.some (test a n))) :=
    Partrec.rfind htest.partrec₂
  apply hp.dom_re.of_eq
  intro a
  simp [Nat.rfind_dom]

/-- One number encodes both time indices of a repeat. -/
def repeatTest (order : EventOrder) (N : Network) (n : ℕ) : Bool :=
  N.admissible && decide (n.unpair.1 < n.unpair.2) &&
    decide (trajectory N order n.unpair.1 = trajectory N order n.unpair.2)

theorem repeatTest_spec (order : EventOrder) (N : Network) :
    stableInstance order N ↔ ∃ n, repeatTest order N n = true := by
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨i, j, hij, heq⟩ := (Semidecision.bounded_iff_repeat N order ha).1 hb
    refine ⟨Nat.pair i j, ?_⟩
    simp [repeatTest, Nat.unpair_pair, ha, hij, heq]
  · rintro ⟨n, hn⟩
    simp only [repeatTest, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact ⟨hn.1.1, (Semidecision.bounded_iff_repeat N order hn.1.1).2
      ⟨n.unpair.1, n.unpair.2, hn.1.2, hn.2⟩⟩

/-- Computability of the explicit test is the remaining semidecision input. -/
theorem stable_re_of_computable_repeatTest (order : EventOrder)
    (h : Computable₂ (repeatTest order)) : REPred (stableInstance order) := by
  exact (exists_computable_bool_re (repeatTest order) h).of_eq
    (fun N => (repeatTest_spec order N).symm)

/-- A computable trajectory and admissibility check give a computable repeat test. -/
theorem repeatTest_computable (order : EventOrder)
    (ha : Computable Network.admissible)
    (ht : Computable₂ (fun N t => trajectory N order t)) :
    Computable₂ (repeatTest order) := by
  let a : Network × ℕ → ℕ := fun p => p.2.unpair.1
  let b : Network × ℕ → ℕ := fun p => p.2.unpair.2
  have hpa : Computable a := (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have hpb : Computable b := (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have hlt : Computable (fun p => decide (a p < b p)) :=
    Primrec.nat_lt.decide.to_comp.comp hpa hpb
  have ht1 : Computable (fun p => trajectory p.1 order (a p)) := ht.comp Computable.fst hpa
  have ht2 : Computable (fun p => trajectory p.1 order (b p)) := ht.comp Computable.fst hpb
  have heq : Computable (fun p => decide (trajectory p.1 order (a p) =
      trajectory p.1 order (b p))) := Primrec.eq.decide.to_comp.comp ht1 ht2
  change Computable (fun p : Network × ℕ => repeatTest order p.1 p.2)
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (ha.comp Computable.fst) hlt) heq

/-- Iteration of a computable parameterized transition is computable. -/
theorem computable_iterate {α β : Type} [Primcodable α] [Primcodable β]
    (f : α → β → β) (x : β) (hf : Computable₂ f) :
    Computable₂ (fun a n => (f a)^[n] x) := by
  have hnext : Computable₂ (fun (p : α × ℕ) (q : ℕ × β) => f p.1 q.2) :=
    (hf.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)).to₂
  have hrec : Computable (fun p : α × ℕ =>
      Nat.rec (motive := fun _ => β) x (fun _ y => f p.1 y) p.2) :=
    Computable.nat_rec Computable.snd (Computable.const x) hnext
  have heq (a : α) (n : ℕ) :
      Nat.rec (motive := fun _ => β) x (fun _ y => f a y) n = (f a)^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [ih, Function.iterate_succ_apply']
  exact hrec.of_eq (fun p => heq p.1 p.2)

/-- A computable transition gives a computable trajectory. -/
theorem trajectory_computable_of_step (order : EventOrder)
    (hs : Computable₂ (fun N x => step N order x)) :
    Computable₂ (fun N t => trajectory N order t) := by
  have hi := computable_iterate (fun N x => step N order x) empty hs
  exact hi.comp Computable.fst (Primrec.succ.comp Primrec.snd).to_comp

/-- Only transition and admissibility computability remain to prove r.e. -/
theorem stable_re_of_step (order : EventOrder)
    (ha : Computable Network.admissible)
    (hs : Computable₂ (fun N x => step N order x)) : REPred (stableInstance order) :=
  stable_re_of_computable_repeatTest order
    (repeatTest_computable order ha (trajectory_computable_of_step order hs))

/-- The only remaining input is computability of the frozen transition. -/
theorem stable_re_of_computable_step (order : EventOrder)
    (hs : Computable₂ (fun N x => step N order x)) : REPred (stableInstance order) :=
  stable_re_of_step order admissible_primrec.to_comp hs

/-- Semidecision for each event order in the frozen challenge. -/
theorem stable_re (order : EventOrder) : REPred (stableInstance order) :=
  stable_re_of_computable_step order (step_primrec order).to_comp

theorem first_conjunct : ∀ order, REPred (stableInstance order) := stable_re

/-- Equal time indices are rejected, even when their snapshots agree. -/
theorem repeatTest_rejects_equal_indices (order : EventOrder) (N : Network) (i : ℕ) :
    repeatTest order N (Nat.pair i i) = false := by
  simp [repeatTest, Nat.unpair_pair]

example : repeatTest .arrivalsFirst (1, [(0, 1)], []) (Nat.pair 0 18) = true := by
  simp only [repeatTest, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]
  decide
example : repeatTest .oldWaitersFirst (1, [(0, 1)], []) (Nat.pair 0 18) = true := by
  simp only [repeatTest, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]
  decide
example : repeatTest .arrivalsFirst (1, [(0, 1)], []) (Nat.pair 0 0) = false := by decide

#print axioms first_conjunct

end QueueComputability
