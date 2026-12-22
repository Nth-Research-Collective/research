import Challenge
import ControllerCorrect

namespace QueueCircuit

open Challenge

/-! Compile any well-formed linear-use `GateCircuit` into an admissible
`Challenge.Network` with clock scale `N.1 = 100 * e`, `e = 100 * (G + 10)`,
period `1800 * e`, strict station priority order
`main < det < relP < relQ < gate < delGate0 < delGate1 < delRelP < delRelQ`,
exact nominal load `≤ 89/100` at every station, and exact acyclic finite routes. -/

/-! ### 1. Clock scale, station indices, and class indices -/

def netE (C : GateCircuit) : ℕ := 100 * (C.gates.length + 10)
def gateBase (C : GateCircuit) (g : ℕ) : ℕ := 2 * netE C + 100 * g
def otherSide (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

theorem netE_ge (C : GateCircuit) : 1000 ≤ netE C := by
  unfold netE; omega

theorem gateBase_lt (C : GateCircuit) {g : ℕ} (hg : g < C.gates.length) :
    gateBase C g + 100 ≤ 3 * netE C - 900 := by
  unfold gateBase netE; omega

theorem otherSide_lt {R k : ℕ} (hk : k < 2 * R) : otherSide k < 2 * R := by
  unfold otherSide; split_ifs <;> omega

theorem otherSide_invol (k : ℕ) : otherSide (otherSide k) = k := by
  unfold otherSide; split_ifs <;> omega

-- Station counts and indices (`K = 2 * C.nRegs`, `G = C.gates.length`).
def stMain (_C : GateCircuit) (k : ℕ) : ℕ := k
def stDet (C : GateCircuit) (k : ℕ) : ℕ := 2 * C.nRegs + k
def stRelP (C : GateCircuit) (p k : ℕ) : ℕ := 4 * C.nRegs + p * (2 * C.nRegs) + k
def stRelQ (C : GateCircuit) (p k : ℕ) : ℕ := 8 * C.nRegs + p * (2 * C.nRegs) + k
def stGate (C : GateCircuit) (p g : ℕ) : ℕ := 12 * C.nRegs + p * C.gates.length + g
def stDelGate0 (C : GateCircuit) (p g : ℕ) : ℕ :=
  12 * C.nRegs + 2 * C.gates.length + p * C.gates.length + g
def stDelGate1 (C : GateCircuit) (p g : ℕ) : ℕ :=
  12 * C.nRegs + 4 * C.gates.length + p * C.gates.length + g
def stDelRelP (C : GateCircuit) (p k j : ℕ) : ℕ :=
  12 * C.nRegs + 6 * C.gates.length + (p * (2 * C.nRegs) + k) * 3 + j
def stDelRelQ (C : GateCircuit) (p k : ℕ) : ℕ :=
  24 * C.nRegs + 6 * C.gates.length + p * (2 * C.nRegs) + k
def numStations (C : GateCircuit) : ℕ := 28 * C.nRegs + 6 * C.gates.length

-- Class indices (grouped contiguously by station in ascending station order).
def clsP (_C : GateCircuit) (k : ℕ) : ℕ := 4 * k
def clsQ (_C : GateCircuit) (k : ℕ) : ℕ := 4 * k + 1
def clsH (_C : GateCircuit) (k : ℕ) : ℕ := 4 * k + 2
def clsL (_C : GateCircuit) (k : ℕ) : ℕ := 4 * k + 3

def clsDetC (C : GateCircuit) (k : ℕ) : ℕ := 8 * C.nRegs + 3 * k
def clsDetProbe (C : GateCircuit) (p k : ℕ) : ℕ := 8 * C.nRegs + 3 * k + 1 + p

def clsRelPProbe (C : GateCircuit) (p k : ℕ) : ℕ :=
  14 * C.nRegs + 4 * (p * (2 * C.nRegs) + k)
def clsRelPIn (C : GateCircuit) (p k j : ℕ) : ℕ :=
  14 * C.nRegs + 4 * (p * (2 * C.nRegs) + k) + 1 + j

def clsRelQProbe (C : GateCircuit) (p k : ℕ) : ℕ :=
  30 * C.nRegs + 2 * (p * (2 * C.nRegs) + k)
def clsRelQIn (C : GateCircuit) (p k : ℕ) : ℕ :=
  30 * C.nRegs + 2 * (p * (2 * C.nRegs) + k) + 1

def clsGateProbe (C : GateCircuit) (p g : ℕ) : ℕ :=
  38 * C.nRegs + 3 * (p * C.gates.length + g)
def clsGateIn0 (C : GateCircuit) (p g : ℕ) : ℕ :=
  38 * C.nRegs + 3 * (p * C.gates.length + g) + 1
def clsGateIn1 (C : GateCircuit) (p g : ℕ) : ℕ :=
  38 * C.nRegs + 3 * (p * C.gates.length + g) + 2

def clsDelGate0 (C : GateCircuit) (p g : ℕ) : ℕ :=
  38 * C.nRegs + 6 * C.gates.length + p * C.gates.length + g
def clsDelGate1 (C : GateCircuit) (p g : ℕ) : ℕ :=
  38 * C.nRegs + 8 * C.gates.length + p * C.gates.length + g
def clsDelRelP (C : GateCircuit) (p k j : ℕ) : ℕ :=
  38 * C.nRegs + 10 * C.gates.length + (p * (2 * C.nRegs) + k) * 3 + j
def clsDelRelQ (C : GateCircuit) (p k : ℕ) : ℕ :=
  50 * C.nRegs + 10 * C.gates.length + p * (2 * C.nRegs) + k

def numClasses (C : GateCircuit) : ℕ := 54 * C.nRegs + 10 * C.gates.length

/-! ### 2. Delay service durations and `classInfo` -/

def originDelayDur (C : GateCircuit) (g : ℕ) : Origin → ℕ
  | .mem i =>
    let gm := C.memOut[i]?.getD 0
    900 * netE C + gateBase C g - (gateBase C gm + 6)
  | .report _ _ => gateBase C g - (netE C + 11)
  | .gateProbe g0 => gateBase C g - (gateBase C g0 + 6)
  | .gateCont g0 => gateBase C g - (gateBase C g0 + 15)

def delGate0Dur (C : GateCircuit) (g : ℕ) : ℕ :=
  match C.gates[g]? with
  | some (GateSpec.unary src) => originDelayDur C g src
  | some (GateSpec.nor src0 _) => originDelayDur C g src0
  | _ => 1

def delGate1Dur (C : GateCircuit) (g : ℕ) : ℕ :=
  match C.gates[g]? with
  | some (GateSpec.nor _ src1) => originDelayDur C g src1
  | _ => 1

def relPGateOf (C : GateCircuit) (k j : ℕ) : ℕ :=
  let t := C.relPOut[k]?.getD (0, 0, 0)
  if j = 0 then t.1 else if j = 1 then t.2.1 else t.2.2

def delRelPDur (C : GateCircuit) (k j : ℕ) : ℕ :=
  600 * netE C - 6 - (gateBase C (relPGateOf C k j) + 6)

def delRelQDur (C : GateCircuit) (k : ℕ) : ℕ :=
  50 * netE C - 6 - (gateBase C (C.relQOut[k]?.getD 0) + 6)

def classInfo (C : GateCircuit) (c : ℕ) : ℕ × ℕ :=
  let K := 2 * C.nRegs
  let G := C.gates.length
  let e := netE C
  if c < 4 * K then
    let k := c / 4; let slot := c % 4
    (stMain C k, if slot = 0 then 500 * e else if slot = 1 then 200 * e
                 else if slot = 2 then 100 * e else e)
  else if c < 7 * K then
    let off := c - 4 * K; let k := off / 3; let slot := off % 3
    (stDet C k, if slot = 0 then 20 else 1)
  else if c < 15 * K then
    let off := c - 7 * K; let pk := off / 4; let slot := off % 4
    let p := pk / K; let k := pk % K
    (stRelP C p k, if slot = 0 then 1 else if slot = 1 then 100 * e + 5
                   else if slot = 2 then 200 * e + 5 else 350 * e + 5)
  else if c < 19 * K then
    let off := c - 15 * K; let pk := off / 2; let slot := off % 2
    let p := pk / K; let k := pk % K
    (stRelQ C p k, if slot = 0 then 1 else 900 * e + 5)
  else if c < 19 * K + 6 * G then
    let off := c - 19 * K; let pg := off / 3; let slot := off % 3
    let p := pg / G; let g := pg % G
    (stGate C p g, if slot = 0 then 1 else 15)
  else if c < 19 * K + 8 * G then
    let off := c - (19 * K + 6 * G); let p := off / G; let g := off % G
    (stDelGate0 C p g, delGate0Dur C g)
  else if c < 19 * K + 10 * G then
    let off := c - (19 * K + 8 * G); let p := off / G; let g := off % G
    (stDelGate1 C p g, delGate1Dur C g)
  else if c < 25 * K + 10 * G then
    let off := c - (19 * K + 10 * G); let pk := off / 3; let j := off % 3
    let p := pk / K; let k := pk % K
    (stDelRelP C p k j, delRelPDur C k j)
  else
    let off := c - (25 * K + 10 * G); let p := off / K; let k := off % K
    (stDelRelQ C p k, delRelQDur C k)

/-! ### 3. Linear-use consumer lookup and exact finite routes -/

inductive Consumer where
  | gate0 (g : ℕ)
  | gate1 (g : ℕ)
  | mem (i : ℕ)
  | relP (k : ℕ) (j : ℕ)
  | relQ (k : ℕ)
  deriving DecidableEq

def findGateContConsumer (C : GateCircuit) (g : ℕ) : Option ℕ :=
  (List.range C.gates.length).find? fun g' => C.gates[g']? == some (GateSpec.unary (.gateCont g))

def findGateProbeConsumer (C : GateCircuit) (g : ℕ) : Option Consumer :=
  let o := Origin.gateProbe g
  match (List.range C.gates.length).find? fun g' =>
      match C.gates[g']? with
      | some (GateSpec.unary s) => s == o
      | some (GateSpec.nor s0 _) => s0 == o
      | _ => false with
  | some g' => some (.gate0 g')
  | none =>
    match (List.range C.gates.length).find? fun g' =>
        match C.gates[g']? with
        | some (GateSpec.nor _ s1) => s1 == o
        | _ => false with
    | some g' => some (.gate1 g')
    | none =>
      match (List.range C.memOut.length).find? fun i => C.memOut[i]? == some g with
      | some i => some (.mem i)
      | none =>
        match (List.range (3 * C.relPOut.length)).find? fun idx =>
            relPGateOf C (idx / 3) (idx % 3) == g with
        | some idx => some (.relP (idx / 3) (idx % 3))
        | none =>
          match (List.range C.relQOut.length).find? fun k => C.relQOut[k]? == some g with
          | some k => some (.relQ k)
          | none => none

def followCont (C : GateCircuit) (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, g =>
    match findGateContConsumer C g with
    | none => []
    | some g' => clsDelGate0 C p g' :: clsGateIn0 C p g' :: followCont C p fuel g'

def followProbe (C : GateCircuit) (p g : ℕ) : List ℕ :=
  match findGateProbeConsumer C g with
  | none => []
  | some (.gate0 g') =>
    match C.gates[g']? with
    | some (GateSpec.unary _) =>
      clsDelGate0 C p g' :: clsGateIn0 C p g' :: followCont C p (C.gates.length - g') g'
    | _ => [clsDelGate0 C p g', clsGateIn0 C p g']
  | some (.gate1 g') => [clsDelGate1 C p g', clsGateIn1 C p g']
  | some (.mem i) =>
    let p' := 1 - p
    clsDelGate0 C p' i :: clsGateIn0 C p' i :: followCont C p' (C.gates.length - i) i
  | some (.relP k j) => [clsDelRelP C p k j, clsRelPIn C p k j]
  | some (.relQ k) => [clsDelRelQ C p k, clsRelQIn C p k]

def detProbeRoute (C : GateCircuit) (p k : ℕ) : List ℕ :=
  let g := C.nMem + k
  clsDetProbe C p k :: clsDelGate0 C p g :: clsGateIn0 C p g ::
    followCont C p (C.gates.length - g) g

def gateProbeRoute (C : GateCircuit) (p g : ℕ) : List ℕ :=
  clsGateProbe C p g :: followProbe C p g

def dataStreams (C : GateCircuit) : List (ℕ × List ℕ) :=
  (List.range 2).flatMap fun p =>
    (List.range (2 * C.nRegs)).map fun k =>
      (p * 900 * netE C, [clsL C k, clsDetC C k, clsH C (otherSide k)])

def relPProbeStreams (C : GateCircuit) : List (ℕ × List ℕ) :=
  (List.range 2).flatMap fun p =>
    (List.range (2 * C.nRegs)).map fun k =>
      (p * 900 * netE C + 600 * netE C - 1, [clsRelPProbe C p k, clsP C k])

def relQProbeStreams (C : GateCircuit) : List (ℕ × List ℕ) :=
  (List.range 2).flatMap fun p =>
    (List.range (2 * C.nRegs)).map fun k =>
      (p * 900 * netE C + 50 * netE C - 1, [clsRelQProbe C p k, clsQ C k])

def detProbeStreams (C : GateCircuit) : List (ℕ × List ℕ) :=
  (List.range 2).flatMap fun p =>
    (List.range (2 * C.nRegs)).map fun k =>
      (p * 900 * netE C + netE C + 10, detProbeRoute C p k)

def gateProbeStreams (C : GateCircuit) : List (ℕ × List ℕ) :=
  (List.range 2).flatMap fun p =>
    (List.range C.gates.length).map fun g =>
      (p * 900 * netE C + gateBase C g + 5, gateProbeRoute C p g)

def compileStreams (C : GateCircuit) : List (ℕ × List ℕ) :=
  dataStreams C ++ relPProbeStreams C ++ relQProbeStreams C ++
  detProbeStreams C ++ gateProbeStreams C

/-- Compile a `GateCircuit` into a `Challenge.Network`. -/
def compileNetwork (C : GateCircuit) : Network :=
  (100 * netE C, (List.range (numClasses C)).map (classInfo C), compileStreams C)

/-! ### 4. Basic network lookup and positivity lemmas -/

theorem compileNetwork_period (C : GateCircuit) :
    (compileNetwork C).period = 1800 * netE C := by
  unfold compileNetwork Network.period; omega

theorem compileNetwork_classes_len (C : GateCircuit) :
    (compileNetwork C).2.1.length = numClasses C := by
  simp [compileNetwork]

theorem compileNetwork_station (C : GateCircuit) {c : ℕ} (hc : c < numClasses C) :
    (compileNetwork C).station c = (classInfo C c).1 := by
  simp [compileNetwork, Network.station, hc]

theorem compileNetwork_service (C : GateCircuit) {c : ℕ} (hc : c < numClasses C) :
    (compileNetwork C).service c = (classInfo C c).2 := by
  simp [compileNetwork, Network.service, hc]

private theorem hdiv_add_mod (x m : ℕ) : x / m * m + x % m = x := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod x m

private theorem pair_lt_two_mul {p x K : ℕ} (hp : p < 2) (hx : x < K) : p * K + x < 2 * K := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem div_mod_pair {p x K : ℕ} (hx : x < K) :
    (p * K + x) / K = p ∧ (p * K + x) % K = x := by
  have hK : 0 < K := Nat.zero_lt_of_lt hx
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hx, Nat.add_zero],
         by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]⟩

theorem classInfo_station_lt (C : GateCircuit) {c : ℕ} (hc : c < numClasses C) :
    (classInfo C c).1 < numStations C := by
  unfold numClasses at hc
  dsimp only [classInfo, numStations, stMain, stDet, stRelP, stRelQ, stGate,
    stDelGate0, stDelGate1, stDelRelP, stDelRelQ]
  by_cases h1 : c < 4 * (2 * C.nRegs)
  · rw [if_pos h1]; dsimp only; omega
  rw [if_neg h1]
  by_cases h2 : c < 7 * (2 * C.nRegs)
  · rw [if_pos h2]; dsimp only; omega
  rw [if_neg h2]
  by_cases h3 : c < 15 * (2 * C.nRegs)
  · rw [if_pos h3]; dsimp only; have := hdiv_add_mod ((c - 7 * (2 * C.nRegs)) / 4) (2 * C.nRegs); omega
  rw [if_neg h3]
  by_cases h4 : c < 19 * (2 * C.nRegs)
  · rw [if_pos h4]; dsimp only; have := hdiv_add_mod ((c - 15 * (2 * C.nRegs)) / 2) (2 * C.nRegs); omega
  rw [if_neg h4]
  by_cases h5 : c < 19 * (2 * C.nRegs) + 6 * C.gates.length
  · rw [if_pos h5]; dsimp only; have := hdiv_add_mod ((c - 19 * (2 * C.nRegs)) / 3) C.gates.length; omega
  rw [if_neg h5]
  by_cases h6 : c < 19 * (2 * C.nRegs) + 8 * C.gates.length
  · rw [if_pos h6]; dsimp only; have := hdiv_add_mod (c - (19 * (2 * C.nRegs) + 6 * C.gates.length)) C.gates.length; omega
  rw [if_neg h6]
  by_cases h7 : c < 19 * (2 * C.nRegs) + 10 * C.gates.length
  · rw [if_pos h7]; dsimp only; have := hdiv_add_mod (c - (19 * (2 * C.nRegs) + 8 * C.gates.length)) C.gates.length; omega
  rw [if_neg h7]
  by_cases h8 : c < 25 * (2 * C.nRegs) + 10 * C.gates.length
  · rw [if_pos h8]; dsimp only; have := hdiv_add_mod ((c - (19 * (2 * C.nRegs) + 10 * C.gates.length)) / 3) (2 * C.nRegs); omega
  rw [if_neg h8]; dsimp only; have := hdiv_add_mod (c - (25 * (2 * C.nRegs) + 10 * C.gates.length)) (2 * C.nRegs); omega

theorem originDelayDur_bounds {C : GateCircuit} (hC : C.WF) {g : ℕ} (hg : g < C.gates.length)
    {o : Origin} (ho : o ∈ gateInputs C.gates[g]) :
    0 < originDelayDur C g o ∧ originDelayDur C g o < 901 * netE C := by
  have he := netE_ge C
  have hgb := gateBase_lt C hg
  have hlt := hC.2.2.2.2.1 g hg o ho
  cases o with
  | mem i =>
    have hmemBnd := hC.2.2.2.2.2.2.1
    dsimp only [originDelayDur]
    by_cases hi : i < C.memOut.length
    · have hgm : C.memOut[i]?.getD 0 < C.gates.length := by
        rw [List.getElem?_eq_getElem hi]; exact hmemBnd _ (List.getElem_mem hi)
      have hgbM := gateBase_lt C hgm
      unfold gateBase at hgb hgbM ⊢; omega
    · rw [List.getElem?_eq_none (Nat.not_lt.mp hi)]; simp only [Option.getD_none]
      unfold gateBase at hgb ⊢; omega
  | report r side =>
    dsimp only [originDelayDur]; unfold gateBase at hgb ⊢; omega
  | gateProbe g0 =>
    simp only [originLt] at hlt
    dsimp only [originDelayDur]; unfold gateBase at hgb ⊢; omega
  | gateCont g0 =>
    simp only [originLt] at hlt
    dsimp only [originDelayDur]; unfold gateBase at hgb ⊢; omega

theorem delGate0Dur_bounds {C : GateCircuit} (hC : C.WF) {g : ℕ} (hg : g < C.gates.length) :
    0 < delGate0Dur C g ∧ delGate0Dur C g < 901 * netE C := by
  have he := netE_ge C
  dsimp only [delGate0Dur]
  rw [List.getElem?_eq_getElem hg]
  cases hgs : C.gates[g] with
  | const1 => dsimp only; omega
  | unary src => exact originDelayDur_bounds hC hg (by simp [gateInputs, hgs])
  | nor s0 s1 => exact originDelayDur_bounds hC hg (by simp [gateInputs, hgs])

theorem delGate1Dur_bounds {C : GateCircuit} (hC : C.WF) {g : ℕ} (hg : g < C.gates.length) :
    0 < delGate1Dur C g ∧ delGate1Dur C g < 901 * netE C := by
  have he := netE_ge C
  dsimp only [delGate1Dur]
  rw [List.getElem?_eq_getElem hg]
  cases hgs : C.gates[g] with
  | const1 => dsimp only; omega
  | unary _ => dsimp only; omega
  | nor s0 s1 => exact originDelayDur_bounds hC hg (by simp [gateInputs, hgs])

theorem relPGateOf_lt {C : GateCircuit} (hC : C.WF) {k : ℕ} (hk : k < 2 * C.nRegs) (j : ℕ) :
    relPGateOf C k j < C.gates.length := by
  have hlen : C.relPOut.length = 2 * C.nRegs := hC.2.1
  have hk' : k < C.relPOut.length := by omega
  have hbnd := hC.2.2.2.2.2.2.2.1 _ (List.getElem_mem hk')
  dsimp only [relPGateOf]
  rw [List.getElem?_eq_getElem hk', Option.getD_some]
  split_ifs <;> [exact hbnd.1; exact hbnd.2.1; exact hbnd.2.2]

theorem delRelPDur_bounds {C : GateCircuit} (hC : C.WF) {k : ℕ} (hk : k < 2 * C.nRegs) (j : ℕ) :
    0 < delRelPDur C k j ∧ delRelPDur C k j < 600 * netE C := by
  have he := netE_ge C
  have hgb := gateBase_lt C (relPGateOf_lt hC hk j)
  dsimp only [delRelPDur]; unfold gateBase at hgb ⊢; omega

theorem delRelQDur_bounds {C : GateCircuit} (hC : C.WF) {k : ℕ} (hk : k < 2 * C.nRegs) :
    0 < delRelQDur C k ∧ delRelQDur C k < 50 * netE C := by
  have he := netE_ge C
  have hlen : C.relQOut.length = 2 * C.nRegs := hC.2.2.1
  have hk' : k < C.relQOut.length := by omega
  have hlt := hC.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hk')
  have hgb := gateBase_lt C hlt
  dsimp only [delRelQDur]
  rw [List.getElem?_eq_getElem hk', Option.getD_some]
  unfold gateBase at hgb ⊢; omega

theorem classInfo_service_pos {C : GateCircuit} (hC : C.WF) {c : ℕ} (hc : c < numClasses C) :
    0 < (classInfo C c).2 := by
  have he := netE_ge C
  unfold numClasses at hc
  dsimp only [classInfo]
  by_cases h1 : c < 4 * (2 * C.nRegs)
  · rw [if_pos h1]; dsimp only; split_ifs <;> omega
  rw [if_neg h1]
  by_cases h2 : c < 7 * (2 * C.nRegs)
  · rw [if_pos h2]; dsimp only; split_ifs <;> omega
  rw [if_neg h2]
  by_cases h3 : c < 15 * (2 * C.nRegs)
  · rw [if_pos h3]; dsimp only; split_ifs <;> omega
  rw [if_neg h3]
  by_cases h4 : c < 19 * (2 * C.nRegs)
  · rw [if_pos h4]; dsimp only; split_ifs <;> omega
  rw [if_neg h4]
  by_cases h5 : c < 19 * (2 * C.nRegs) + 6 * C.gates.length
  · rw [if_pos h5]; dsimp only; split_ifs <;> omega
  rw [if_neg h5]
  by_cases h6 : c < 19 * (2 * C.nRegs) + 8 * C.gates.length
  · rw [if_pos h6]; exact (delGate0Dur_bounds hC (Nat.mod_lt _ (by omega : 0 < C.gates.length))).1
  rw [if_neg h6]
  by_cases h7 : c < 19 * (2 * C.nRegs) + 10 * C.gates.length
  · rw [if_pos h7]; exact (delGate1Dur_bounds hC (Nat.mod_lt _ (by omega : 0 < C.gates.length))).1
  rw [if_neg h7]
  by_cases h8 : c < 25 * (2 * C.nRegs) + 10 * C.gates.length
  · rw [if_pos h8]; exact (delRelPDur_bounds hC (Nat.mod_lt _ (by omega : 0 < 2 * C.nRegs)) _).1
  rw [if_neg h8]; exact (delRelQDur_bounds hC (Nat.mod_lt _ (by omega : 0 < 2 * C.nRegs))).1

/-! ### 5. Exact station/service lookup formulas and disjoint class bands -/

theorem clsP_info (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    clsP C k < numClasses C ∧ classInfo C (clsP C k) = (stMain C k, 500 * netE C) := by
  refine ⟨by unfold clsP numClasses; omega, ?_⟩
  dsimp only [classInfo, clsP]
  rw [if_pos (by omega)]
  simp [show 4 * k / 4 = k by omega, show 4 * k % 4 = 0 by omega]

theorem clsQ_info (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    clsQ C k < numClasses C ∧ classInfo C (clsQ C k) = (stMain C k, 200 * netE C) := by
  refine ⟨by unfold clsQ numClasses; omega, ?_⟩
  dsimp only [classInfo, clsQ]
  rw [if_pos (by omega)]
  simp [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega]

theorem clsH_info (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    clsH C k < numClasses C ∧ classInfo C (clsH C k) = (stMain C k, 100 * netE C) := by
  refine ⟨by unfold clsH numClasses; omega, ?_⟩
  dsimp only [classInfo, clsH]
  rw [if_pos (by omega)]
  simp [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega]

theorem clsL_info (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    clsL C k < numClasses C ∧ classInfo C (clsL C k) = (stMain C k, netE C) := by
  refine ⟨by unfold clsL numClasses; omega, ?_⟩
  dsimp only [classInfo, clsL]
  rw [if_pos (by omega)]
  simp [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega]

theorem clsDetC_info (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    clsDetC C k < numClasses C ∧ classInfo C (clsDetC C k) = (stDet C k, 20) := by
  refine ⟨by unfold clsDetC numClasses; omega, ?_⟩
  dsimp only [classInfo, clsDetC]
  rw [if_neg (by omega), if_pos (by omega)]
  have hs : 8 * C.nRegs + 3 * k - 4 * (2 * C.nRegs) = 3 * k := by omega
  simp [hs, show 3 * k / 3 = k by omega, show 3 * k % 3 = 0 by omega]

theorem clsDetProbe_info (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    clsDetProbe C p k < numClasses C ∧ classInfo C (clsDetProbe C p k) = (stDet C k, 1) := by
  refine ⟨by unfold clsDetProbe numClasses; omega, ?_⟩
  dsimp only [classInfo, clsDetProbe]
  rw [if_neg (by omega), if_pos (by omega)]
  have hs : 8 * C.nRegs + 3 * k + 1 + p - 4 * (2 * C.nRegs) = 3 * k + (1 + p) := by omega
  simp [hs, show (3 * k + (1 + p)) / 3 = k by omega, show (3 * k + (1 + p)) % 3 = 1 + p by omega]

theorem clsRelPProbe_info (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    clsRelPProbe C p k < numClasses C ∧ classInfo C (clsRelPProbe C p k) = (stRelP C p k, 1) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  refine ⟨by unfold clsRelPProbe numClasses; omega, ?_⟩
  dsimp only [classInfo, clsRelPProbe]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 14 * C.nRegs + 4 * (p * (2 * C.nRegs) + k) - 7 * (2 * C.nRegs) =
      4 * (p * (2 * C.nRegs) + k) := by omega
  have hd : 4 * (p * (2 * C.nRegs) + k) / 4 = p * (2 * C.nRegs) + k := by omega
  have hm : 4 * (p * (2 * C.nRegs) + k) % 4 = 0 := by omega
  simp [hs, hd, hm, hdp, hmp]

theorem clsRelPIn_info (C : GateCircuit) {p k j : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) (hj : j < 3) :
    clsRelPIn C p k j < numClasses C ∧
    classInfo C (clsRelPIn C p k j) =
      (stRelP C p k, if j = 0 then 100 * netE C + 5 else if j = 1 then 200 * netE C + 5 else 350 * netE C + 5) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  refine ⟨by unfold clsRelPIn numClasses; omega, ?_⟩
  dsimp only [classInfo, clsRelPIn]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 14 * C.nRegs + 4 * (p * (2 * C.nRegs) + k) + 1 + j - 7 * (2 * C.nRegs) =
      4 * (p * (2 * C.nRegs) + k) + (1 + j) := by omega
  have hd : (4 * (p * (2 * C.nRegs) + k) + (1 + j)) / 4 = p * (2 * C.nRegs) + k := by omega
  have hm : (4 * (p * (2 * C.nRegs) + k) + (1 + j)) % 4 = 1 + j := by omega
  simp only [hs, hd, hm, hdp, hmp]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp

theorem clsRelQProbe_info (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    clsRelQProbe C p k < numClasses C ∧ classInfo C (clsRelQProbe C p k) = (stRelQ C p k, 1) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  refine ⟨by unfold clsRelQProbe numClasses; omega, ?_⟩
  dsimp only [classInfo, clsRelQProbe]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 30 * C.nRegs + 2 * (p * (2 * C.nRegs) + k) - 15 * (2 * C.nRegs) =
      2 * (p * (2 * C.nRegs) + k) := by omega
  have hd : 2 * (p * (2 * C.nRegs) + k) / 2 = p * (2 * C.nRegs) + k := by omega
  have hm : 2 * (p * (2 * C.nRegs) + k) % 2 = 0 := by omega
  simp [hs, hd, hm, hdp, hmp]

theorem clsRelQIn_info (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    clsRelQIn C p k < numClasses C ∧ classInfo C (clsRelQIn C p k) = (stRelQ C p k, 900 * netE C + 5) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  refine ⟨by unfold clsRelQIn numClasses; omega, ?_⟩
  dsimp only [classInfo, clsRelQIn]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 30 * C.nRegs + 2 * (p * (2 * C.nRegs) + k) + 1 - 15 * (2 * C.nRegs) =
      2 * (p * (2 * C.nRegs) + k) + 1 := by omega
  have hd : (2 * (p * (2 * C.nRegs) + k) + 1) / 2 = p * (2 * C.nRegs) + k := by omega
  have hm : (2 * (p * (2 * C.nRegs) + k) + 1) % 2 = 1 := by omega
  simp [hs, hd, hm, hdp, hmp]

theorem clsGateProbe_info (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    clsGateProbe C p g < numClasses C ∧ classInfo C (clsGateProbe C p g) = (stGate C p g, 1) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  refine ⟨by unfold clsGateProbe numClasses; omega, ?_⟩
  dsimp only [classInfo, clsGateProbe]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 3 * (p * C.gates.length + g) - 19 * (2 * C.nRegs) =
      3 * (p * C.gates.length + g) := by omega
  have hd : 3 * (p * C.gates.length + g) / 3 = p * C.gates.length + g := by omega
  have hm : 3 * (p * C.gates.length + g) % 3 = 0 := by omega
  simp [hs, hd, hm, hdp, hmp]

theorem clsGateIn0_info (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    clsGateIn0 C p g < numClasses C ∧ classInfo C (clsGateIn0 C p g) = (stGate C p g, 15) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  refine ⟨by unfold clsGateIn0 numClasses; omega, ?_⟩
  dsimp only [classInfo, clsGateIn0]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 3 * (p * C.gates.length + g) + 1 - 19 * (2 * C.nRegs) =
      3 * (p * C.gates.length + g) + 1 := by omega
  have hd : (3 * (p * C.gates.length + g) + 1) / 3 = p * C.gates.length + g := by omega
  have hm : (3 * (p * C.gates.length + g) + 1) % 3 = 1 := by omega
  simp [hs, hd, hm, hdp, hmp]

theorem clsGateIn1_info (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    clsGateIn1 C p g < numClasses C ∧ classInfo C (clsGateIn1 C p g) = (stGate C p g, 15) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  refine ⟨by unfold clsGateIn1 numClasses; omega, ?_⟩
  dsimp only [classInfo, clsGateIn1]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 3 * (p * C.gates.length + g) + 2 - 19 * (2 * C.nRegs) =
      3 * (p * C.gates.length + g) + 2 := by omega
  have hd : (3 * (p * C.gates.length + g) + 2) / 3 = p * C.gates.length + g := by omega
  have hm : (3 * (p * C.gates.length + g) + 2) % 3 = 2 := by omega
  simp [hs, hd, hm, hdp, hmp]

theorem clsDelGate0_info (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    clsDelGate0 C p g < numClasses C ∧
    classInfo C (clsDelGate0 C p g) = (stDelGate0 C p g, delGate0Dur C g) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  refine ⟨by unfold clsDelGate0 numClasses; omega, ?_⟩
  dsimp only [classInfo, clsDelGate0]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 6 * C.gates.length + p * C.gates.length + g -
      (19 * (2 * C.nRegs) + 6 * C.gates.length) = p * C.gates.length + g := by omega
  simp [hs, hdp, hmp]

theorem clsDelGate1_info (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    clsDelGate1 C p g < numClasses C ∧
    classInfo C (clsDelGate1 C p g) = (stDelGate1 C p g, delGate1Dur C g) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  refine ⟨by unfold clsDelGate1 numClasses; omega, ?_⟩
  dsimp only [classInfo, clsDelGate1]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 8 * C.gates.length + p * C.gates.length + g -
      (19 * (2 * C.nRegs) + 8 * C.gates.length) = p * C.gates.length + g := by omega
  simp [hs, hdp, hmp]

theorem clsDelRelP_info (C : GateCircuit) {p k j : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) (hj : j < 3) :
    clsDelRelP C p k j < numClasses C ∧
    classInfo C (clsDelRelP C p k j) = (stDelRelP C p k j, delRelPDur C k j) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  refine ⟨by unfold clsDelRelP numClasses; omega, ?_⟩
  dsimp only [classInfo, clsDelRelP]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 10 * C.gates.length + (p * (2 * C.nRegs) + k) * 3 + j -
      (19 * (2 * C.nRegs) + 10 * C.gates.length) = (p * (2 * C.nRegs) + k) * 3 + j := by omega
  have hd : ((p * (2 * C.nRegs) + k) * 3 + j) / 3 = p * (2 * C.nRegs) + k := by omega
  have hm : ((p * (2 * C.nRegs) + k) * 3 + j) % 3 = j := by omega
  simp [hs, hd, hm, hdp, hmp]

theorem clsDelRelQ_info (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    clsDelRelQ C p k < numClasses C ∧
    classInfo C (clsDelRelQ C p k) = (stDelRelQ C p k, delRelQDur C k) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  refine ⟨by unfold clsDelRelQ numClasses; omega, ?_⟩
  dsimp only [classInfo, clsDelRelQ]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hs : 50 * C.nRegs + 10 * C.gates.length + p * (2 * C.nRegs) + k -
      (25 * (2 * C.nRegs) + 10 * C.gates.length) = p * (2 * C.nRegs) + k := by omega
  simp [hs, hdp, hmp]

/-! ### 6. Consumer specification and route validity (`compileStreams_valid`) -/

private theorem find?_some_mem {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem findGateProbeConsumer_spec {C : GateCircuit} (hC : C.WF) {g : ℕ} {con : Consumer}
    (h : findGateProbeConsumer C g = some con) :
    match con with
    | .gate0 g' => g' < C.gates.length ∧
        (C.gates[g']? = some (.unary (.gateProbe g)) ∨ ∃ s1, C.gates[g']? = some (.nor (.gateProbe g) s1))
    | .gate1 g' => g' < C.gates.length ∧ ∃ s0, C.gates[g']? = some (.nor s0 (.gateProbe g))
    | .mem i => i < C.nMem ∧ C.memOut[i]? = some g
    | .relP k j => k < 2 * C.nRegs ∧ j < 3 ∧ relPGateOf C k j = g
    | .relQ k => k < 2 * C.nRegs ∧ C.relQOut[k]? = some g := by
  dsimp only [findGateProbeConsumer] at h
  cases hf1 : (List.range C.gates.length).find? (fun g' =>
      match C.gates[g']? with
      | some (GateSpec.unary s) => s == Origin.gateProbe g
      | some (GateSpec.nor s0 _) => s0 == Origin.gateProbe g
      | _ => false) with
  | some g' =>
    rw [hf1] at h; injection h with hc; subst hc
    obtain ⟨hm, hp⟩ := find?_some_mem hf1
    refine ⟨List.mem_range.mp hm, ?_⟩
    cases hsp : C.gates[g']? with
    | none => simp [hsp] at hp
    | some sp =>
      cases sp with
      | const1 => simp [hsp] at hp
      | unary s => left; simp only [hsp, beq_iff_eq] at hp; rw [hp]
      | nor s0 s1 => right; simp only [hsp, beq_iff_eq] at hp; exact ⟨s1, by rw [hp]⟩
  | none =>
    rw [hf1] at h
    cases hf2 : (List.range C.gates.length).find? (fun g' =>
        match C.gates[g']? with
        | some (GateSpec.nor _ s1) => s1 == Origin.gateProbe g
        | _ => false) with
    | some g' =>
      rw [hf2] at h; injection h with hc; subst hc
      obtain ⟨hm, hp⟩ := find?_some_mem hf2
      refine ⟨List.mem_range.mp hm, ?_⟩
      cases hsp : C.gates[g']? with
      | none => simp [hsp] at hp
      | some sp =>
        cases sp with
        | const1 => simp [hsp] at hp
        | unary _ => simp [hsp] at hp
        | nor s0 s1 => simp only [hsp, beq_iff_eq] at hp; exact ⟨s0, by rw [hp]⟩
    | none =>
      rw [hf2] at h
      cases hf3 : (List.range C.memOut.length).find? (fun i => C.memOut[i]? == some g) with
      | some i =>
        rw [hf3] at h; injection h with hc; subst hc
        obtain ⟨hm, hp⟩ := find?_some_mem hf3
        have hi : i < C.nMem := by have := List.mem_range.mp hm; rw [hC.1] at this; exact this
        exact ⟨hi, by simpa using hp⟩
      | none =>
        rw [hf3] at h
        cases hf4 : (List.range (3 * C.relPOut.length)).find?
            (fun idx => relPGateOf C (idx / 3) (idx % 3) == g) with
        | some idx =>
          rw [hf4] at h; injection h with hc; subst hc
          obtain ⟨hm, hp⟩ := find?_some_mem hf4
          have hlt := List.mem_range.mp hm; rw [hC.2.1] at hlt
          exact ⟨by omega, by omega, by simpa using hp⟩
        | none =>
          rw [hf4] at h
          cases hf5 : (List.range C.relQOut.length).find? (fun k => C.relQOut[k]? == some g) with
          | some k =>
            rw [hf5] at h; injection h with hc; subst hc
            obtain ⟨hm, hp⟩ := find?_some_mem hf5
            have hk : k < 2 * C.nRegs := by have := List.mem_range.mp hm; rw [hC.2.2.1] at this; exact this
            exact ⟨hk, by simpa using hp⟩
          | none => rw [hf5] at h; cases h

private theorem followCont_classes_lt {C : GateCircuit} {p : ℕ} (hp : p < 2) :
    ∀ fuel g, ∀ c ∈ followCont C p fuel g, c < numClasses C := by
  intro fuel
  induction fuel with
  | zero => intro g c hc; simp [followCont] at hc
  | succ fuel ih =>
    intro g c hc
    unfold followCont at hc
    cases hfind : findGateContConsumer C g with
    | none => simp [hfind] at hc
    | some g' =>
      simp only [hfind, List.mem_cons] at hc
      have hg' : g' < C.gates.length := List.mem_range.mp (find?_some_mem hfind).1
      rcases hc with rfl | rfl | hc
      · exact (clsDelGate0_info C hp hg').1
      · exact (clsGateIn0_info C hp hg').1
      · exact ih g' c hc

private theorem followProbe_classes_lt {C : GateCircuit} (hC : C.WF) {p g : ℕ} (hp : p < 2) :
    ∀ c ∈ followProbe C p g, c < numClasses C := by
  intro c hc
  unfold followProbe at hc
  cases hfind : findGateProbeConsumer C g with
  | none => simp [hfind] at hc
  | some con =>
    simp only [hfind] at hc
    have hspec := findGateProbeConsumer_spec hC hfind
    cases con with
    | gate0 g' =>
      obtain ⟨hg'Lt, hsp⟩ := hspec
      rcases hsp with hsp | ⟨s1, hsp⟩
      · simp only [hsp, List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact (clsDelGate0_info C hp hg'Lt).1
        · exact (clsGateIn0_info C hp hg'Lt).1
        · exact followCont_classes_lt hp _ _ c hc
      · simp only [hsp, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact (clsDelGate0_info C hp hg'Lt).1
        · exact (clsGateIn0_info C hp hg'Lt).1
    | gate1 g' =>
      obtain ⟨hg'Lt, _⟩ := hspec
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact (clsDelGate1_info C hp hg'Lt).1
      · exact (clsGateIn1_info C hp hg'Lt).1
    | mem i =>
      obtain ⟨hiLt, _⟩ := hspec
      have hiG := (hC.2.2.2.2.2.2.2.2.2.1 i hiLt).1
      have hp' : 1 - p < 2 := by omega
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact (clsDelGate0_info C hp' hiG).1
      · exact (clsGateIn0_info C hp' hiG).1
      · exact followCont_classes_lt hp' _ _ c hc
    | relP k j =>
      obtain ⟨hk, hj, _⟩ := hspec
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact (clsDelRelP_info C hp hk hj).1
      · exact (clsRelPIn_info C hp hk hj).1
    | relQ k =>
      obtain ⟨hk, _⟩ := hspec
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact (clsDelRelQ_info C hp hk).1
      · exact (clsRelQIn_info C hp hk).1

theorem compileStreams_valid {C : GateCircuit} (hC : C.WF) :
    ∀ sr ∈ compileStreams C,
      sr.1 < 1800 * netE C ∧ !sr.2.isEmpty ∧ ∀ c ∈ sr.2, c < numClasses C := by
  have he := netE_ge C
  intro sr hsr
  simp only [compileStreams, List.mem_append] at hsr
  rcases hsr with (((hsr | hsr) | hsr) | hsr) | hsr
  · simp only [dataStreams, List.mem_flatMap, List.mem_range, List.mem_map] at hsr
    obtain ⟨p, hp, k, hk, rfl⟩ := hsr
    refine ⟨by rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega, by simp, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact (clsL_info C hk).1
    · exact (clsDetC_info C hk).1
    · exact (clsH_info C (otherSide_lt hk)).1
  · simp only [relPProbeStreams, List.mem_flatMap, List.mem_range, List.mem_map] at hsr
    obtain ⟨p, hp, k, hk, rfl⟩ := hsr
    refine ⟨by rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega, by simp, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (clsRelPProbe_info C hp hk).1
    · exact (clsP_info C hk).1
  · simp only [relQProbeStreams, List.mem_flatMap, List.mem_range, List.mem_map] at hsr
    obtain ⟨p, hp, k, hk, rfl⟩ := hsr
    refine ⟨by rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega, by simp, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (clsRelQProbe_info C hp hk).1
    · exact (clsQ_info C hk).1
  · simp only [detProbeStreams, List.mem_flatMap, List.mem_range, List.mem_map] at hsr
    obtain ⟨p, hp, k, hk, rfl⟩ := hsr
    have hg : C.nMem + k < C.gates.length := (hC.2.2.2.2.2.2.2.2.2.2 k hk).1
    refine ⟨by rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega,
      by simp [detProbeRoute], fun c hc => ?_⟩
    simp only [detProbeRoute, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact (clsDetProbe_info C hp hk).1
    · exact (clsDelGate0_info C hp hg).1
    · exact (clsGateIn0_info C hp hg).1
    · exact followCont_classes_lt hp _ _ c hc
  · simp only [gateProbeStreams, List.mem_flatMap, List.mem_range, List.mem_map] at hsr
    obtain ⟨p, hp, g, hg, rfl⟩ := hsr
    have hgb := gateBase_lt C hg
    refine ⟨by rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega,
      by simp [gateProbeRoute], fun c hc => ?_⟩
    simp only [gateProbeRoute, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact (clsGateProbe_info C hp hg).1
    · exact followProbe_classes_lt hC hp c hc

/-! ### 7. Unique root recovery (`routeRoot`) and `detAndGateClasses_nodup` -/

private def detAndGateClasses (C : GateCircuit) : List ℕ :=
  (detProbeStreams C).flatMap Prod.snd ++ (gateProbeStreams C).flatMap Prod.snd

/-- Walk backwards from a `gate0` slot `(p, g)` along `.unary (.gateCont prev)` edges
to its unique root stream (`inl (p, k)` for `detProbe`, `inr (p, g0)` for `gateProbe`). -/
private def gate0Root (C : GateCircuit) (p : ℕ) : ℕ → ℕ → Option (Sum (ℕ × ℕ) (ℕ × ℕ))
  | 0, _ => none
  | fuel + 1, g =>
    match C.gates[g]? with
    | some (GateSpec.unary (.gateCont prev)) => gate0Root C p fuel prev
    | some (GateSpec.unary (.report _ _)) => some (Sum.inl (p, g - C.nMem))
    | some (GateSpec.unary (.mem i)) => some (Sum.inr (1 - p, C.memOut[i]?.getD 0))
    | some (GateSpec.unary (.gateProbe g0)) => some (Sum.inr (p, g0))
    | some (GateSpec.nor (.gateProbe g0) _) => some (Sum.inr (p, g0))
    | _ => none

/-- Recover the unique stream `(detProbe p k)` or `(gateProbe p g)` owning class `c`. -/
private def routeRoot (C : GateCircuit) (c : ℕ) : Option (Sum (ℕ × ℕ) (ℕ × ℕ)) :=
  let K := 2 * C.nRegs
  let G := C.gates.length
  if c < 4 * K then none
  else if c < 7 * K then
    let off := c - 4 * K; let k := off / 3; let slot := off % 3
    if slot = 0 then none else some (Sum.inl (slot - 1, k))
  else if c < 15 * K then
    let off := c - 7 * K; let pk := off / 4; let slot := off % 4
    let p := pk / K; let k := pk % K
    if slot = 0 then none else some (Sum.inr (p, relPGateOf C k (slot - 1)))
  else if c < 19 * K then
    let off := c - 15 * K; let pk := off / 2; let slot := off % 2
    let p := pk / K; let k := pk % K
    if slot = 0 then none else some (Sum.inr (p, C.relQOut[k]?.getD 0))
  else if c < 19 * K + 6 * G then
    let off := c - 19 * K; let pg := off / 3; let slot := off % 3
    let p := pg / G; let g := pg % G
    if slot = 0 then some (Sum.inr (p, g))
    else if slot = 1 then gate0Root C p (G + 1) g
    else match C.gates[g]? with
         | some (GateSpec.nor _ (.gateProbe g1)) => some (Sum.inr (p, g1))
         | _ => none
  else if c < 19 * K + 8 * G then
    let off := c - (19 * K + 6 * G); let p := off / G; let g := off % G
    gate0Root C p (G + 1) g
  else if c < 19 * K + 10 * G then
    let off := c - (19 * K + 8 * G); let p := off / G; let g := off % G
    match C.gates[g]? with
    | some (GateSpec.nor _ (.gateProbe g1)) => some (Sum.inr (p, g1))
    | _ => none
  else if c < 25 * K + 10 * G then
    let off := c - (19 * K + 10 * G); let pk := off / 3; let j := off % 3
    let p := pk / K; let k := pk % K
    some (Sum.inr (p, relPGateOf C k j))
  else
    let off := c - (25 * K + 10 * G); let p := off / K; let k := off % K
    some (Sum.inr (p, C.relQOut[k]?.getD 0))

private theorem gate0Root_fuel_indep {C : GateCircuit} (hC : C.WF) (p : ℕ) :
    ∀ g < C.gates.length, ∀ f1 f2, g < f1 → g < f2 →
      gate0Root C p f1 g = gate0Root C p f2 g := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro hg f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1 =>
      cases f2 with
      | zero => omega
      | succ f2 =>
        unfold gate0Root
        cases hsp : C.gates[g]? with
        | none => rfl
        | some sp =>
          cases sp with
          | const1 => rfl
          | nor s0 _ => cases s0 <;> rfl
          | unary s =>
            cases s with
            | mem _ => rfl
            | report _ _ => rfl
            | gateProbe _ => rfl
            | gateCont prev =>
              have hlt : prev < g := by
                rw [List.getElem?_eq_getElem hg] at hsp
                exact hC.2.2.2.2.1 g hg (.gateCont prev) (by simp [Option.some.inj hsp, gateInputs])
              exact ih prev hlt (Nat.lt_trans hlt hg) f1 f2 (by omega) (by omega)

private theorem routeRoot_clsDetProbe (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    routeRoot C (clsDetProbe C p k) = some (Sum.inl (p, k)) := by
  dsimp only [routeRoot, clsDetProbe]
  rw [if_neg (by omega), if_pos (by omega)]
  have hs : 8 * C.nRegs + 3 * k + 1 + p - 4 * (2 * C.nRegs) = 3 * k + (1 + p) := by omega
  simp [hs, show (3 * k + (1 + p)) / 3 = k by omega, show (3 * k + (1 + p)) % 3 = 1 + p by omega]

private theorem routeRoot_clsGateProbe (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    routeRoot C (clsGateProbe C p g) = some (Sum.inr (p, g)) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  dsimp only [routeRoot, clsGateProbe]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 3 * (p * C.gates.length + g) - 19 * (2 * C.nRegs) =
      3 * (p * C.gates.length + g) := by omega
  have hd : 3 * (p * C.gates.length + g) / 3 = p * C.gates.length + g := by omega
  have hm : 3 * (p * C.gates.length + g) % 3 = 0 := by omega
  simp [hs, hd, hm, hdp, hmp]

private theorem routeRoot_clsGateIn0 (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    routeRoot C (clsGateIn0 C p g) = gate0Root C p (C.gates.length + 1) g := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  dsimp only [routeRoot, clsGateIn0]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 3 * (p * C.gates.length + g) + 1 - 19 * (2 * C.nRegs) =
      3 * (p * C.gates.length + g) + 1 := by omega
  have hd : (3 * (p * C.gates.length + g) + 1) / 3 = p * C.gates.length + g := by omega
  have hm : (3 * (p * C.gates.length + g) + 1) % 3 = 1 := by omega
  simp [hs, hd, hm, hdp, hmp]

private theorem routeRoot_clsDelGate0 (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    routeRoot C (clsDelGate0 C p g) = gate0Root C p (C.gates.length + 1) g := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  dsimp only [routeRoot, clsDelGate0]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 6 * C.gates.length + p * C.gates.length + g -
      (19 * (2 * C.nRegs) + 6 * C.gates.length) = p * C.gates.length + g := by omega
  simp [hs, hdp, hmp]

private theorem routeRoot_clsGateIn1 (C : GateCircuit) {p g g1 : ℕ} (hp : p < 2) (hg : g < C.gates.length)
    {s0 : Origin} (hsp : C.gates[g]? = some (.nor s0 (.gateProbe g1))) :
    routeRoot C (clsGateIn1 C p g) = some (Sum.inr (p, g1)) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  dsimp only [routeRoot, clsGateIn1]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 3 * (p * C.gates.length + g) + 2 - 19 * (2 * C.nRegs) =
      3 * (p * C.gates.length + g) + 2 := by omega
  have hd : (3 * (p * C.gates.length + g) + 2) / 3 = p * C.gates.length + g := by omega
  have hm : (3 * (p * C.gates.length + g) + 2) % 3 = 2 := by omega
  simp [hs, hd, hm, hdp, hmp, hsp]

private theorem routeRoot_clsDelGate1 (C : GateCircuit) {p g g1 : ℕ} (hp : p < 2) (hg : g < C.gates.length)
    {s0 : Origin} (hsp : C.gates[g]? = some (.nor s0 (.gateProbe g1))) :
    routeRoot C (clsDelGate1 C p g) = some (Sum.inr (p, g1)) := by
  have hlt := pair_lt_two_mul hp hg
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hg
  dsimp only [routeRoot, clsDelGate1]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 8 * C.gates.length + p * C.gates.length + g -
      (19 * (2 * C.nRegs) + 8 * C.gates.length) = p * C.gates.length + g := by omega
  simp [hs, hdp, hmp, hsp]

private theorem routeRoot_clsRelPIn (C : GateCircuit) {p k j : ℕ} (hp : p < 2)
    (hk : k < 2 * C.nRegs) (hj : j < 3) :
    routeRoot C (clsRelPIn C p k j) = some (Sum.inr (p, relPGateOf C k j)) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  dsimp only [routeRoot, clsRelPIn]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 14 * C.nRegs + 4 * (p * (2 * C.nRegs) + k) + 1 + j - 7 * (2 * C.nRegs) =
      4 * (p * (2 * C.nRegs) + k) + (1 + j) := by omega
  have hd : (4 * (p * (2 * C.nRegs) + k) + (1 + j)) / 4 = p * (2 * C.nRegs) + k := by omega
  have hm : (4 * (p * (2 * C.nRegs) + k) + (1 + j)) % 4 = 1 + j := by omega
  simp [hs, hd, hm, hdp, hmp]

private theorem routeRoot_clsDelRelP (C : GateCircuit) {p k j : ℕ} (hp : p < 2)
    (hk : k < 2 * C.nRegs) (hj : j < 3) :
    routeRoot C (clsDelRelP C p k j) = some (Sum.inr (p, relPGateOf C k j)) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  dsimp only [routeRoot, clsDelRelP]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 38 * C.nRegs + 10 * C.gates.length + (p * (2 * C.nRegs) + k) * 3 + j -
      (19 * (2 * C.nRegs) + 10 * C.gates.length) = (p * (2 * C.nRegs) + k) * 3 + j := by omega
  have hd : ((p * (2 * C.nRegs) + k) * 3 + j) / 3 = p * (2 * C.nRegs) + k := by omega
  have hm : ((p * (2 * C.nRegs) + k) * 3 + j) % 3 = j := by omega
  simp [hs, hd, hm, hdp, hmp]

private theorem routeRoot_clsRelQIn (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    routeRoot C (clsRelQIn C p k) = some (Sum.inr (p, C.relQOut[k]?.getD 0)) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  dsimp only [routeRoot, clsRelQIn]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hs : 30 * C.nRegs + 2 * (p * (2 * C.nRegs) + k) + 1 - 15 * (2 * C.nRegs) =
      2 * (p * (2 * C.nRegs) + k) + 1 := by omega
  have hd : (2 * (p * (2 * C.nRegs) + k) + 1) / 2 = p * (2 * C.nRegs) + k := by omega
  have hm : (2 * (p * (2 * C.nRegs) + k) + 1) % 2 = 1 := by omega
  simp [hs, hd, hm, hdp, hmp]

private theorem routeRoot_clsDelRelQ (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    routeRoot C (clsDelRelQ C p k) = some (Sum.inr (p, C.relQOut[k]?.getD 0)) := by
  have hlt := pair_lt_two_mul hp hk
  obtain ⟨hdp, hmp⟩ := div_mod_pair (p := p) hk
  dsimp only [routeRoot, clsDelRelQ]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hs : 50 * C.nRegs + 10 * C.gates.length + p * (2 * C.nRegs) + k -
      (25 * (2 * C.nRegs) + 10 * C.gates.length) = p * (2 * C.nRegs) + k := by omega
  simp [hs, hdp, hmp]

theorem findGateContConsumer_gt {C : GateCircuit} (hC : C.WF) {g g' : ℕ}
    (h : findGateContConsumer C g = some g') :
    g < g' ∧ g' < C.gates.length ∧ C.gates[g']? = some (.unary (.gateCont g)) := by
  obtain ⟨hm, hp⟩ := find?_some_mem h
  have hg' : g' < C.gates.length := List.mem_range.mp hm
  have hsp : C.gates[g']? = some (.unary (.gateCont g)) := by simpa using hp
  have hsp' : C.gates[g'] = .unary (.gateCont g) := by
    rw [List.getElem?_eq_getElem hg'] at hsp; exact Option.some.inj hsp
  have hlt := hC.2.2.2.2.1 g' hg' (.gateCont g) (by simp [gateInputs, hsp'])
  exact ⟨hlt, hg', hsp⟩

private theorem followCont_routeRoot {C : GateCircuit} (hC : C.WF) {p : ℕ} (hp : p < 2)
    {rt : Option (Sum (ℕ × ℕ) (ℕ × ℕ))} :
    ∀ fuel g, g < C.gates.length → gate0Root C p (C.gates.length + 1) g = rt →
      ∀ c ∈ followCont C p fuel g, routeRoot C c = rt := by
  intro fuel
  induction fuel with
  | zero => intro g _ _ c hc; simp [followCont] at hc
  | succ fuel ih =>
    intro g hg hrt c hc
    unfold followCont at hc
    cases hf : findGateContConsumer C g with
    | none => simp [hf] at hc
    | some g' =>
      obtain ⟨hgt, hg', hsp⟩ := findGateContConsumer_gt hC hf
      have hrt' : gate0Root C p (C.gates.length + 1) g' = rt := by
        rw [gate0Root, hsp]; dsimp only
        rw [gate0Root_fuel_indep hC p g hg C.gates.length (C.gates.length + 1) hg (by omega)]
        exact hrt
      simp only [hf, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · rw [routeRoot_clsDelGate0 C hp hg', hrt']
      · rw [routeRoot_clsGateIn0 C hp hg', hrt']
      · exact ih g' hg' hrt' c hc

private theorem detProbeRoute_routeRoot {C : GateCircuit} (hC : C.WF) {p k c : ℕ}
    (hp : p < 2) (hk : k < 2 * C.nRegs) (hc : c ∈ detProbeRoute C p k) :
    routeRoot C c = some (Sum.inl (p, k)) := by
  have hg := hC.2.2.2.2.2.2.2.2.2.2 k hk
  have hrt : gate0Root C p (C.gates.length + 1) (C.nMem + k) = some (Sum.inl (p, k)) := by
    rw [gate0Root, hg.2]; simp
  simp only [detProbeRoute, List.mem_cons] at hc
  rcases hc with rfl | rfl | rfl | hc
  · exact routeRoot_clsDetProbe C hp hk
  · rw [routeRoot_clsDelGate0 C hp hg.1, hrt]
  · rw [routeRoot_clsGateIn0 C hp hg.1, hrt]
  · exact followCont_routeRoot hC hp _ _ hg.1 hrt c hc

private theorem gateProbeRoute_routeRoot {C : GateCircuit} (hC : C.WF) {p g c : ℕ}
    (hp : p < 2) (hg : g < C.gates.length) (hc : c ∈ gateProbeRoute C p g) :
    routeRoot C c = some (Sum.inr (p, g)) := by
  simp only [gateProbeRoute, List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact routeRoot_clsGateProbe C hp hg
  · unfold followProbe at hc
    cases hfind : findGateProbeConsumer C g with
    | none => simp [hfind] at hc
    | some con =>
      simp only [hfind] at hc
      have hspec := findGateProbeConsumer_spec hC hfind
      cases con with
      | gate0 g' =>
        obtain ⟨hg'Lt, hsp⟩ := hspec
        rcases hsp with hsp | ⟨s1, hsp⟩
        · have hrt : gate0Root C p (C.gates.length + 1) g' = some (Sum.inr (p, g)) := by
            rw [gate0Root, hsp]
          simp only [hsp, List.mem_cons] at hc
          rcases hc with rfl | rfl | hc
          · rw [routeRoot_clsDelGate0 C hp hg'Lt, hrt]
          · rw [routeRoot_clsGateIn0 C hp hg'Lt, hrt]
          · exact followCont_routeRoot hC hp _ _ hg'Lt hrt c hc
        · have hrt : gate0Root C p (C.gates.length + 1) g' = some (Sum.inr (p, g)) := by
            rw [gate0Root, hsp]
          simp only [hsp, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · rw [routeRoot_clsDelGate0 C hp hg'Lt, hrt]
          · rw [routeRoot_clsGateIn0 C hp hg'Lt, hrt]
      | gate1 g' =>
        obtain ⟨hg'Lt, s0, hsp⟩ := hspec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact routeRoot_clsDelGate1 C hp hg'Lt hsp
        · exact routeRoot_clsGateIn1 C hp hg'Lt hsp
      | mem i =>
        obtain ⟨hiLt, hmeq⟩ := hspec
        have hiSpec := hC.2.2.2.2.2.2.2.2.2.1 i hiLt
        have hp' : 1 - p < 2 := by omega
        have hrt : gate0Root C (1 - p) (C.gates.length + 1) i = some (Sum.inr (p, g)) := by
          rw [gate0Root, hiSpec.2]; dsimp only; rw [hmeq]; simp [show 1 - (1 - p) = p by omega]
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · rw [routeRoot_clsDelGate0 C hp' hiSpec.1, hrt]
        · rw [routeRoot_clsGateIn0 C hp' hiSpec.1, hrt]
        · exact followCont_routeRoot hC hp' _ _ hiSpec.1 hrt c hc
      | relP k j =>
        obtain ⟨hk, hj, hgEq⟩ := hspec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [routeRoot_clsDelRelP C hp hk hj, hgEq]
        · rw [routeRoot_clsRelPIn C hp hk hj, hgEq]
      | relQ k =>
        obtain ⟨hk, hgEq⟩ := hspec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [routeRoot_clsDelRelQ C hp hk, hgEq]; rfl
        · rw [routeRoot_clsRelQIn C hp hk, hgEq]; rfl

private theorem followCont_mem_gt {C : GateCircuit} (hC : C.WF) {p : ℕ} :
    ∀ fuel g c, c ∈ followCont C p fuel g →
      ∃ g', g < g' ∧ g' < C.gates.length ∧ (c = clsDelGate0 C p g' ∨ c = clsGateIn0 C p g') := by
  intro fuel
  induction fuel with
  | zero => intro g c hc; simp [followCont] at hc
  | succ fuel ih =>
    intro g c hc
    unfold followCont at hc
    cases hf : findGateContConsumer C g with
    | none => simp [hf] at hc
    | some g' =>
      obtain ⟨hgt, hg', _⟩ := findGateContConsumer_gt hC hf
      simp only [hf, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact ⟨g', hgt, hg', Or.inl rfl⟩
      · exact ⟨g', hgt, hg', Or.inr rfl⟩
      · obtain ⟨g'', hgt', hg'', hEq⟩ := ih g' c hc
        exact ⟨g'', Nat.lt_trans hgt hgt', hg'', hEq⟩

private theorem followCont_nodup {C : GateCircuit} (hC : C.WF) {p : ℕ} (hp : p < 2) :
    ∀ fuel g, (followCont C p fuel g).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro g; simp [followCont]
  | succ fuel ih =>
    intro g
    unfold followCont
    cases hf : findGateContConsumer C g with
    | none => simp
    | some g' =>
      obtain ⟨_, hg', _⟩ := findGateContConsumer_gt hC hf
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ih g'⟩
      · intro hm
        rcases List.mem_cons.mp hm with h | hm
        · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelGate0 clsGateIn0 at h <;> omega
        · obtain ⟨g'', hgt, hg'', h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
            rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
            first | (unfold clsDelGate0 at h; omega) | (unfold clsDelGate0 clsGateIn0 at h; omega)
      · intro hm
        obtain ⟨g'', hgt, hg'', h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
          rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
          first | (unfold clsGateIn0 clsDelGate0 at h; omega) | (unfold clsGateIn0 at h; omega)

private theorem nodup_flatMap_range {α : Type} (n : ℕ) (f : ℕ → List α)
    (hsingle : ∀ i < n, (f i).Nodup)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ f i, x ∉ f j) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => hsingle i (List.mem_range.mp hi), ?_⟩
  exact List.nodup_range.imp_of_mem fun {i j} hi hj hne x hxi hxj =>
    hdisj i (List.mem_range.mp hi) j (List.mem_range.mp hj) hne x hxi hxj

private theorem detAndGateClasses_nodup {C : GateCircuit} (hC : C.WF) :
    (detAndGateClasses C).Nodup := by
  have hDetND : ((detProbeStreams C).flatMap Prod.snd).Nodup := by
    unfold detProbeStreams
    rw [List.flatMap_assoc]
    apply nodup_flatMap_range 2
    · intro p hp
      rw [List.flatMap_map]
      apply nodup_flatMap_range (2 * C.nRegs)
      · intro k hk
        have hg := (hC.2.2.2.2.2.2.2.2.2.2 k hk).1
        unfold detProbeRoute
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ?_, followCont_nodup hC hp _ _⟩
        · intro hm; rcases List.mem_cons.mp hm with h | hm
          · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDetProbe clsDelGate0 at h <;> omega
          · rcases List.mem_cons.mp hm with h | hm
            · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDetProbe clsGateIn0 at h <;> omega
            · obtain ⟨g'', _, hg'', h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
                rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
                first | (unfold clsDetProbe clsDelGate0 at h; omega) | (unfold clsDetProbe clsGateIn0 at h; omega)
        · intro hm; rcases List.mem_cons.mp hm with h | hm
          · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelGate0 clsGateIn0 at h <;> omega
          · obtain ⟨g'', hgt, hg'', h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
              rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
              first | (unfold clsDelGate0 at h; omega) | (unfold clsDelGate0 clsGateIn0 at h; omega)
        · intro hm
          obtain ⟨g'', hgt, hg'', h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
            rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
            first | (unfold clsGateIn0 clsDelGate0 at h; omega) | (unfold clsGateIn0 at h; omega)
      · intro k1 hk1 k2 hk2 hne c hc1 hc2
        have r1 := detProbeRoute_routeRoot hC hp hk1 hc1
        have r2 := detProbeRoute_routeRoot hC hp hk2 hc2
        rw [r1] at r2; injection r2 with h1; injection h1 with h2; exact hne (Prod.mk.inj h2).2
    · intro p1 hp1 p2 hp2 hne c hc1 hc2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc1 hc2
      obtain ⟨_, ⟨k1, hk1, rfl⟩, hc1⟩ := hc1
      obtain ⟨_, ⟨k2, hk2, rfl⟩, hc2⟩ := hc2
      have r1 := detProbeRoute_routeRoot hC hp1 hk1 hc1
      have r2 := detProbeRoute_routeRoot hC hp2 hk2 hc2
      rw [r1] at r2; injection r2 with h1; injection h1 with h2; exact hne (Prod.mk.inj h2).1
  have hGateSingle : ∀ p < 2, ∀ g < C.gates.length, (gateProbeRoute C p g).Nodup := by
    intro p hp g hg
    unfold gateProbeRoute
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · unfold followProbe at hm
      cases hfind : findGateProbeConsumer C g with
      | none => simp [hfind] at hm
      | some con =>
        simp only [hfind] at hm
        have hspec := findGateProbeConsumer_spec hC hfind
        cases con with
        | gate0 g' =>
          obtain ⟨hg', hsp⟩ := hspec
          rcases hsp with hsp | ⟨_, hsp⟩
          · simp only [hsp, List.mem_cons] at hm
            rcases hm with h | h | hm
            · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsGateProbe clsDelGate0 at h <;> omega
            · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsGateProbe clsGateIn0 at h <;> omega
            · obtain ⟨_, _, _, h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
                rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
                first | (unfold clsGateProbe clsDelGate0 at h; omega) | (unfold clsGateProbe clsGateIn0 at h; omega)
          · simp only [hsp, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h <;> rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
              first | (unfold clsGateProbe clsDelGate0 at h; omega) | (unfold clsGateProbe clsGateIn0 at h; omega)
        | gate1 g' =>
          obtain ⟨hg', _⟩ := hspec
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
            first | (unfold clsGateProbe clsDelGate1 at h; omega) | (unfold clsGateProbe clsGateIn1 at h; omega)
        | mem i =>
          obtain ⟨hi, _⟩ := hspec
          have hiG := (hC.2.2.2.2.2.2.2.2.2.1 i hi).1
          simp only [List.mem_cons] at hm
          rcases hm with h | h | hm
          · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsGateProbe clsDelGate0 at h <;> omega
          · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsGateProbe clsGateIn0 at h <;> omega
          · obtain ⟨_, _, _, h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
              rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
              first | (unfold clsGateProbe clsDelGate0 at h; omega) | (unfold clsGateProbe clsGateIn0 at h; omega)
        | relP k j =>
          obtain ⟨hk, hj, _⟩ := hspec
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
            first | (unfold clsGateProbe clsDelRelP at h; omega) | (unfold clsGateProbe clsRelPIn at h; omega)
        | relQ k =>
          obtain ⟨hk, _⟩ := hspec
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
            first | (unfold clsGateProbe clsDelRelQ at h; omega) | (unfold clsGateProbe clsRelQIn at h; omega)
    · unfold followProbe
      cases hfind : findGateProbeConsumer C g with
      | none => simp
      | some con =>
        have hspec := findGateProbeConsumer_spec hC hfind
        cases con with
        | gate0 g' =>
          dsimp only
          obtain ⟨hg', hsp⟩ := hspec
          rcases hsp with hsp | ⟨_, hsp⟩
          · rw [hsp]; dsimp only; rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, followCont_nodup hC hp _ _⟩
            · intro hm; rcases List.mem_cons.mp hm with h | hm
              · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelGate0 clsGateIn0 at h <;> omega
              · obtain ⟨_, hgt, _, h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
                  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
                  first | (unfold clsDelGate0 at h; omega) | (unfold clsDelGate0 clsGateIn0 at h; omega)
            · intro hm
              obtain ⟨_, hgt, _, h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
                rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
                first | (unfold clsGateIn0 clsDelGate0 at h; omega) | (unfold clsGateIn0 at h; omega)
          · rw [hsp]; dsimp only; simp
            rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelGate0 clsGateIn0 <;> omega
        | gate1 g' =>
          dsimp only
          obtain ⟨hg', _⟩ := hspec
          simp; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelGate1 clsGateIn1 <;> omega
        | mem i =>
          dsimp only
          obtain ⟨hi, _⟩ := hspec
          have hiG := (hC.2.2.2.2.2.2.2.2.2.1 i hi).1
          have hp' : 1 - p < 2 := by omega
          rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, followCont_nodup hC hp' _ _⟩
          · intro hm; rcases List.mem_cons.mp hm with h | hm
            · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelGate0 clsGateIn0 at h <;> omega
            · obtain ⟨_, hgt, _, h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
                rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
                first | (unfold clsDelGate0 at h; omega) | (unfold clsDelGate0 clsGateIn0 at h; omega)
          · intro hm
            obtain ⟨_, hgt, _, h | h⟩ := followCont_mem_gt hC _ _ _ hm <;>
              rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
              first | (unfold clsGateIn0 clsDelGate0 at h; omega) | (unfold clsGateIn0 at h; omega)
        | relP k j =>
          obtain ⟨hk, hj, _⟩ := hspec
          simp; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelRelP clsRelPIn <;> omega
        | relQ k =>
          obtain ⟨hk, _⟩ := hspec
          simp; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> unfold clsDelRelQ clsRelQIn <;> omega
  have hGateND : ((gateProbeStreams C).flatMap Prod.snd).Nodup := by
    unfold gateProbeStreams
    rw [List.flatMap_assoc]
    apply nodup_flatMap_range 2
    · intro p hp
      rw [List.flatMap_map]
      apply nodup_flatMap_range C.gates.length
      · intro g hg; exact hGateSingle p hp g hg
      · intro g1 hg1 g2 hg2 hne c hc1 hc2
        have r1 := gateProbeRoute_routeRoot hC hp hg1 hc1
        have r2 := gateProbeRoute_routeRoot hC hp hg2 hc2
        rw [r1] at r2; injection r2 with h1; injection h1 with h2; exact hne (Prod.mk.inj h2).2
    · intro p1 hp1 p2 hp2 hne c hc1 hc2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc1 hc2
      obtain ⟨_, ⟨g1, hg1, rfl⟩, hc1⟩ := hc1
      obtain ⟨_, ⟨g2, hg2, rfl⟩, hc2⟩ := hc2
      have r1 := gateProbeRoute_routeRoot hC hp1 hg1 hc1
      have r2 := gateProbeRoute_routeRoot hC hp2 hg2 hc2
      rw [r1] at r2; injection r2 with h1; injection h1 with h2; exact hne (Prod.mk.inj h2).1
  unfold detAndGateClasses
  rw [List.nodup_append]
  refine ⟨hDetND, hGateND, ?_⟩
  intro c1 hc1 c2 hc2 hEq
  subst hEq
  simp only [detProbeStreams, List.mem_flatMap, List.mem_map, List.mem_range] at hc1
  obtain ⟨_, ⟨p1, hp1, k1, hk1, rfl⟩, hc1⟩ := hc1
  simp only [gateProbeStreams, List.mem_flatMap, List.mem_map, List.mem_range] at hc2
  obtain ⟨_, ⟨p2, hp2, g2, hg2, rfl⟩, hc2⟩ := hc2
  have r1 := detProbeRoute_routeRoot hC hp1 hk1 hc1
  have r2 := gateProbeRoute_routeRoot hC hp2 hg2 hc2
  rw [r1] at r2; simp at r2

/-! ### 8. Station work bounds and `compileNetwork_admissible` -/

private theorem work_eq_flatMap (N : Network) (s : ℕ) :
    N.work s = ((N.2.2.flatMap Prod.snd).map
      (fun c => if N.station c == s then N.service c else 0)).sum := by
  unfold Network.work
  induction N.2.2 with
  | nil => simp
  | cons sr rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, ih]

private theorem sum_map_le_of_nodup_subset {l u : List ℕ} (hl : l.Nodup)
    (hsub : ∀ x ∈ l, x ∈ u) (f : ℕ → ℕ) :
    (l.map f).sum ≤ (u.map f).sum := by
  induction l generalizing u with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∈ u := hsub a List.mem_cons_self
    obtain ⟨u1, u2, rfl⟩ := List.append_of_mem ha
    have hsub' : ∀ x ∈ t, x ∈ u1 ++ u2 := by
      intro x hx
      have hxu := hsub x (List.mem_cons_of_mem _ hx)
      rcases List.mem_append.mp hxu with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact absurd hx hl.1
        · exact List.mem_append_right _ h2'
    have hrec := ih hl.2 hsub'
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrec ⊢
    omega

private theorem sum_map_filter_eq (l : List ℕ) (P : ℕ → Bool) (f : ℕ → ℕ) :
    (l.map (fun c => if P c then f c else 0)).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases P a <;> simp [ih]

private theorem work_split_streams (C : GateCircuit) (s : ℕ) :
    let N := compileNetwork C
    let w : List ℕ → ℕ := fun cs => (cs.map fun c => if N.station c == s then N.service c else 0).sum
    N.work s =
      w ((dataStreams C).flatMap Prod.snd) +
      w ((relPProbeStreams C).flatMap Prod.snd) +
      w ((relQProbeStreams C).flatMap Prod.snd) +
      w (detAndGateClasses C) := by
  dsimp only
  rw [work_eq_flatMap]
  simp only [compileNetwork, compileStreams, detAndGateClasses, List.flatMap_append,
    List.map_append, List.sum_append]
  omega

private theorem sum_range_single (n k : ℕ) (hk : k < n) (f : ℕ → ℕ)
    (hzero : ∀ i < n, i ≠ k → f i = 0) :
    ((List.range n).map f).sum = f k := by
  have h : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x < n) →
      (l.map f).sum = if k ∈ l then f k else 0 := by
    intro l
    induction l with
    | nil => intros; simp
    | cons a t ih =>
      intro hnd hlt
      rw [List.nodup_cons] at hnd
      have ht := ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.mem_cons, ht]
      by_cases hak : a = k
      · subst hak; simp [hnd.1]
      · have hfa : f a = 0 := hzero a (hlt a List.mem_cons_self) hak
        by_cases hkt : k ∈ t <;> simp [Ne.symm hak, hfa, hkt]
  rw [h (List.range n) List.nodup_range (fun x hx => List.mem_range.mp hx),
    if_pos (List.mem_range.mpr hk)]

private theorem sum_range_zero (n : ℕ) (f : ℕ → ℕ) (hzero : ∀ i < n, f i = 0) :
    ((List.range n).map f).sum = 0 := by
  have h : ∀ l : List ℕ, (∀ x ∈ l, x < n) → (l.map f).sum = 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hlt; simp [hzero a (hlt a List.mem_cons_self),
        ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
  exact h (List.range n) (fun x hx => List.mem_range.mp hx)

private theorem dataStreams_work_le (C : GateCircuit) (s : ℕ) :
    let N := compileNetwork C
    (((dataStreams C).flatMap Prod.snd).map
      (fun c => if N.station c == s then N.service c else 0)).sum =
      if s < 2 * C.nRegs then 2 * (100 * netE C + netE C)
      else if s < 4 * C.nRegs then 40
      else 0 := by
  dsimp only
  set N := compileNetwork C
  set f : ℕ → ℕ := fun c => if N.station c == s then N.service c else 0
  have hf_flat : (((dataStreams C).flatMap Prod.snd).map f).sum =
      2 * ((List.range (2 * C.nRegs)).map fun k =>
        f (clsL C k) + f (clsDetC C k) + f (clsH C (otherSide k))).sum := by
    unfold dataStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
      List.flatMap_map, List.map_append, List.sum_append]
    have hsum : ∀ l : List ℕ,
        ((l.flatMap fun k => [clsL C k, clsDetC C k, clsH C (otherSide k)]).map f).sum =
        (l.map fun k => f (clsL C k) + f (clsDetC C k) + f (clsH C (otherSide k))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, ih]; omega
    rw [hsum]; omega
  rw [hf_flat]
  have hsplit : ((List.range (2 * C.nRegs)).map fun k =>
        f (clsL C k) + f (clsDetC C k) + f (clsH C (otherSide k))).sum =
      ((List.range (2 * C.nRegs)).map fun k => f (clsL C k)).sum +
      ((List.range (2 * C.nRegs)).map fun k => f (clsDetC C k)).sum +
      ((List.range (2 * C.nRegs)).map fun k => f (clsH C (otherSide k))).sum := by
    have h : ∀ l : List ℕ, (l.map fun k => f (clsL C k) + f (clsDetC C k) + f (clsH C (otherSide k))).sum =
        (l.map fun k => f (clsL C k)).sum + (l.map fun k => f (clsDetC C k)).sum +
        (l.map fun k => f (clsH C (otherSide k))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp [ih]; omega
    exact h _
  rw [hsplit]
  by_cases hs1 : s < 2 * C.nRegs
  · rw [if_pos hs1]
    have hL : ((List.range (2 * C.nRegs)).map fun k => f (clsL C k)).sum = netE C := by
      rw [sum_range_single (2 * C.nRegs) s hs1]
      · have hi := clsL_info C hs1
        simp [f, N, compileNetwork_station C hi.1, compileNetwork_service C hi.1, hi.2, stMain]
      · intro k hk hne
        have hi := clsL_info C hk
        simp [f, N, compileNetwork_station C hi.1, hi.2, stMain, hne]
    have hD : ((List.range (2 * C.nRegs)).map fun k => f (clsDetC C k)).sum = 0 := by
      apply sum_range_zero; intro k hk
      have hi := clsDetC_info C hk
      simp only [f, N, compileNetwork_station C hi.1, hi.2, stDet, beq_iff_eq]
      rw [if_neg (by omega)]
    have hH : ((List.range (2 * C.nRegs)).map fun k => f (clsH C (otherSide k))).sum = 100 * netE C := by
      rw [sum_range_single (2 * C.nRegs) (otherSide s) (otherSide_lt hs1)]
      · have hi := clsH_info C hs1
        simp [f, N, otherSide_invol, compileNetwork_station C hi.1, compileNetwork_service C hi.1,
          hi.2, stMain]
      · intro k hk hne
        have hne' : otherSide k ≠ s := fun hEq => hne (by rw [← hEq, otherSide_invol])
        have hi := clsH_info C (otherSide_lt hk)
        simp [f, N, compileNetwork_station C hi.1, hi.2, stMain, hne']
    omega
  · rw [if_neg hs1]
    have hL : ((List.range (2 * C.nRegs)).map fun k => f (clsL C k)).sum = 0 := by
      apply sum_range_zero; intro k hk
      have hi := clsL_info C hk
      simp only [f, N, compileNetwork_station C hi.1, hi.2, stMain, beq_iff_eq]
      rw [if_neg (by omega)]
    have hH : ((List.range (2 * C.nRegs)).map fun k => f (clsH C (otherSide k))).sum = 0 := by
      apply sum_range_zero; intro k hk
      have hi := clsH_info C (otherSide_lt hk)
      have hlt := otherSide_lt hk
      simp only [f, N, compileNetwork_station C hi.1, hi.2, stMain, beq_iff_eq]
      rw [if_neg (by omega)]
    by_cases hs2 : s < 4 * C.nRegs
    · rw [if_pos hs2]
      have hD : ((List.range (2 * C.nRegs)).map fun k => f (clsDetC C k)).sum = 20 := by
        rw [sum_range_single (2 * C.nRegs) (s - 2 * C.nRegs) (by omega)]
        · have hi := clsDetC_info C (by omega : s - 2 * C.nRegs < 2 * C.nRegs)
          simp only [f, N, compileNetwork_station C hi.1, compileNetwork_service C hi.1, hi.2, stDet,
            show 2 * C.nRegs + (s - 2 * C.nRegs) = s by omega, beq_self_eq_true, ite_true]
        · intro k hk hne
          have hi := clsDetC_info C hk
          simp only [f, N, compileNetwork_station C hi.1, hi.2, stDet, beq_iff_eq]
          rw [if_neg (by omega)]
      omega
    · rw [if_neg hs2]
      have hD : ((List.range (2 * C.nRegs)).map fun k => f (clsDetC C k)).sum = 0 := by
        apply sum_range_zero; intro k hk
        have hi := clsDetC_info C hk
        simp only [f, N, compileNetwork_station C hi.1, hi.2, stDet, beq_iff_eq]
        rw [if_neg (by omega)]
      omega

private theorem relPProbeStreams_work (C : GateCircuit) (s : ℕ) :
    let N := compileNetwork C
    (((relPProbeStreams C).flatMap Prod.snd).map
      (fun c => if N.station c == s then N.service c else 0)).sum =
      if s < 2 * C.nRegs then 2 * (500 * netE C)
      else if 4 * C.nRegs ≤ s ∧ s < 8 * C.nRegs then 1
      else 0 := by
  dsimp only
  set N := compileNetwork C
  set f : ℕ → ℕ := fun c => if N.station c == s then N.service c else 0
  have hf_flat : (((relPProbeStreams C).flatMap Prod.snd).map f).sum =
      ((List.range (2 * C.nRegs)).map fun k => f (clsRelPProbe C 0 k) + f (clsP C k)).sum +
      ((List.range (2 * C.nRegs)).map fun k => f (clsRelPProbe C 1 k) + f (clsP C k)).sum := by
    unfold relPProbeStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
      List.flatMap_map, List.map_append, List.sum_append]
    have hsum : ∀ (p : ℕ) (l : List ℕ),
        ((l.flatMap fun k => [clsRelPProbe C p k, clsP C k]).map f).sum =
        (l.map fun k => f (clsRelPProbe C p k) + f (clsP C k)).sum := by
      intro p l; induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, ih]; omega
    rw [hsum 0, hsum 1]
  rw [hf_flat]
  have hsp : ∀ p, ((List.range (2 * C.nRegs)).map fun k => f (clsRelPProbe C p k) + f (clsP C k)).sum =
      ((List.range (2 * C.nRegs)).map fun k => f (clsRelPProbe C p k)).sum +
      ((List.range (2 * C.nRegs)).map fun k => f (clsP C k)).sum := by
    intro p
    have h : ∀ l : List ℕ, (l.map fun k => f (clsRelPProbe C p k) + f (clsP C k)).sum =
        (l.map fun k => f (clsRelPProbe C p k)).sum + (l.map fun k => f (clsP C k)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp [ih]; omega
    exact h _
  rw [hsp 0, hsp 1]
  have hPsum : ((List.range (2 * C.nRegs)).map fun k => f (clsP C k)).sum =
      if s < 2 * C.nRegs then 500 * netE C else 0 := by
    by_cases hs : s < 2 * C.nRegs
    · rw [if_pos hs, sum_range_single (2 * C.nRegs) s hs]
      · have hi := clsP_info C hs
        simp [f, N, compileNetwork_station C hi.1, compileNetwork_service C hi.1, hi.2, stMain]
      · intro k hk hne
        have hi := clsP_info C hk
        simp [f, N, compileNetwork_station C hi.1, hi.2, stMain, hne]
    · rw [if_neg hs]; apply sum_range_zero; intro k hk
      have hi := clsP_info C hk
      simp only [f, N, compileNetwork_station C hi.1, hi.2, stMain, beq_iff_eq]
      rw [if_neg (by omega)]
  have hRPsum : ∀ p < 2, ((List.range (2 * C.nRegs)).map fun k => f (clsRelPProbe C p k)).sum =
      if 4 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 4 * C.nRegs + (p + 1) * (2 * C.nRegs) then 1 else 0 := by
    intro p hp
    have hmul : (p + 1) * (2 * C.nRegs) = p * (2 * C.nRegs) + 2 * C.nRegs := Nat.succ_mul _ _
    by_cases hs : 4 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 4 * C.nRegs + (p + 1) * (2 * C.nRegs)
    · rw [if_pos hs, sum_range_single (2 * C.nRegs) (s - (4 * C.nRegs + p * (2 * C.nRegs))) (by omega)]
      · have hi := clsRelPProbe_info C hp (by omega : s - (4 * C.nRegs + p * (2 * C.nRegs)) < 2 * C.nRegs)
        simp only [f, N, compileNetwork_station C hi.1, compileNetwork_service C hi.1, hi.2, stRelP,
          show 4 * C.nRegs + p * (2 * C.nRegs) + (s - (4 * C.nRegs + p * (2 * C.nRegs))) = s by omega,
          beq_self_eq_true, ite_true]
      · intro k hk hne
        have hi := clsRelPProbe_info C hp hk
        simp only [f, N, compileNetwork_station C hi.1, hi.2, stRelP, beq_iff_eq]
        rw [if_neg (by omega)]
    · rw [if_neg hs]; apply sum_range_zero; intro k hk
      have hi := clsRelPProbe_info C hp hk
      simp only [f, N, compileNetwork_station C hi.1, hi.2, stRelP, beq_iff_eq]
      rw [if_neg (by omega)]
  rw [hPsum, hRPsum 0 (by omega), hRPsum 1 (by omega)]
  split_ifs <;> omega

private theorem relQProbeStreams_work (C : GateCircuit) (s : ℕ) :
    let N := compileNetwork C
    (((relQProbeStreams C).flatMap Prod.snd).map
      (fun c => if N.station c == s then N.service c else 0)).sum =
      if s < 2 * C.nRegs then 2 * (200 * netE C)
      else if 8 * C.nRegs ≤ s ∧ s < 12 * C.nRegs then 1
      else 0 := by
  dsimp only
  set N := compileNetwork C
  set f : ℕ → ℕ := fun c => if N.station c == s then N.service c else 0
  have hf_flat : (((relQProbeStreams C).flatMap Prod.snd).map f).sum =
      ((List.range (2 * C.nRegs)).map fun k => f (clsRelQProbe C 0 k) + f (clsQ C k)).sum +
      ((List.range (2 * C.nRegs)).map fun k => f (clsRelQProbe C 1 k) + f (clsQ C k)).sum := by
    unfold relQProbeStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
      List.flatMap_map, List.map_append, List.sum_append]
    have hsum : ∀ (p : ℕ) (l : List ℕ),
        ((l.flatMap fun k => [clsRelQProbe C p k, clsQ C k]).map f).sum =
        (l.map fun k => f (clsRelQProbe C p k) + f (clsQ C k)).sum := by
      intro p l; induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, ih]; omega
    rw [hsum 0, hsum 1]
  rw [hf_flat]
  have hsp : ∀ p, ((List.range (2 * C.nRegs)).map fun k => f (clsRelQProbe C p k) + f (clsQ C k)).sum =
      ((List.range (2 * C.nRegs)).map fun k => f (clsRelQProbe C p k)).sum +
      ((List.range (2 * C.nRegs)).map fun k => f (clsQ C k)).sum := by
    intro p
    have h : ∀ l : List ℕ, (l.map fun k => f (clsRelQProbe C p k) + f (clsQ C k)).sum =
        (l.map fun k => f (clsRelQProbe C p k)).sum + (l.map fun k => f (clsQ C k)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp [ih]; omega
    exact h _
  rw [hsp 0, hsp 1]
  have hQsum : ((List.range (2 * C.nRegs)).map fun k => f (clsQ C k)).sum =
      if s < 2 * C.nRegs then 200 * netE C else 0 := by
    by_cases hs : s < 2 * C.nRegs
    · rw [if_pos hs, sum_range_single (2 * C.nRegs) s hs]
      · have hi := clsQ_info C hs
        simp [f, N, compileNetwork_station C hi.1, compileNetwork_service C hi.1, hi.2, stMain]
      · intro k hk hne
        have hi := clsQ_info C hk
        simp [f, N, compileNetwork_station C hi.1, hi.2, stMain, hne]
    · rw [if_neg hs]; apply sum_range_zero; intro k hk
      have hi := clsQ_info C hk
      simp only [f, N, compileNetwork_station C hi.1, hi.2, stMain, beq_iff_eq]
      rw [if_neg (by omega)]
  have hRQsum : ∀ p < 2, ((List.range (2 * C.nRegs)).map fun k => f (clsRelQProbe C p k)).sum =
      if 8 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 8 * C.nRegs + (p + 1) * (2 * C.nRegs) then 1 else 0 := by
    intro p hp
    have hmul : (p + 1) * (2 * C.nRegs) = p * (2 * C.nRegs) + 2 * C.nRegs := Nat.succ_mul _ _
    by_cases hs : 8 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 8 * C.nRegs + (p + 1) * (2 * C.nRegs)
    · rw [if_pos hs, sum_range_single (2 * C.nRegs) (s - (8 * C.nRegs + p * (2 * C.nRegs))) (by omega)]
      · have hi := clsRelQProbe_info C hp (by omega : s - (8 * C.nRegs + p * (2 * C.nRegs)) < 2 * C.nRegs)
        simp only [f, N, compileNetwork_station C hi.1, compileNetwork_service C hi.1, hi.2, stRelQ,
          show 8 * C.nRegs + p * (2 * C.nRegs) + (s - (8 * C.nRegs + p * (2 * C.nRegs))) = s by omega,
          beq_self_eq_true, ite_true]
      · intro k hk hne
        have hi := clsRelQProbe_info C hp hk
        simp only [f, N, compileNetwork_station C hi.1, hi.2, stRelQ, beq_iff_eq]
        rw [if_neg (by omega)]
    · rw [if_neg hs]; apply sum_range_zero; intro k hk
      have hi := clsRelQProbe_info C hp hk
      simp only [f, N, compileNetwork_station C hi.1, hi.2, stRelQ, beq_iff_eq]
      rw [if_neg (by omega)]
  rw [hQsum, hRQsum 0 (by omega), hRQsum 1 (by omega)]
  split_ifs <;> omega

/-- Every `c ∈ detAndGateClasses C` has `routeRoot C c ≠ none`. -/
private theorem detAndGateClasses_root_ne_none {C : GateCircuit} (hC : C.WF) {c : ℕ}
    (hc : c ∈ detAndGateClasses C) : routeRoot C c ≠ none := by
  simp only [detAndGateClasses, detProbeStreams, gateProbeStreams, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨_, ⟨p, hp, k, hk, rfl⟩, hc⟩ | ⟨_, ⟨p, hp, g, hg, rfl⟩, hc⟩
  · rw [detProbeRoute_routeRoot hC hp hk hc]; simp
  · rw [gateProbeRoute_routeRoot hC hp hg hc]; simp

private theorem classInfo_fst_eq (C : GateCircuit) (c : ℕ) :
    (classInfo C c).1 =
      if c < 4 * (2 * C.nRegs) then c / 4
      else if c < 7 * (2 * C.nRegs) then 2 * C.nRegs + (c - 4 * (2 * C.nRegs)) / 3
      else if c < 15 * (2 * C.nRegs) then 4 * C.nRegs + (c - 7 * (2 * C.nRegs)) / 4
      else if c < 19 * (2 * C.nRegs) then 8 * C.nRegs + (c - 15 * (2 * C.nRegs)) / 2
      else if c < 19 * (2 * C.nRegs) + 6 * C.gates.length then
        12 * C.nRegs + (c - 19 * (2 * C.nRegs)) / 3
      else if c < 19 * (2 * C.nRegs) + 8 * C.gates.length then
        12 * C.nRegs + 2 * C.gates.length + (c - (19 * (2 * C.nRegs) + 6 * C.gates.length))
      else if c < 19 * (2 * C.nRegs) + 10 * C.gates.length then
        12 * C.nRegs + 4 * C.gates.length + (c - (19 * (2 * C.nRegs) + 8 * C.gates.length))
      else if c < 25 * (2 * C.nRegs) + 10 * C.gates.length then
        12 * C.nRegs + 6 * C.gates.length + (c - (19 * (2 * C.nRegs) + 10 * C.gates.length))
      else
        24 * C.nRegs + 6 * C.gates.length + (c - (25 * (2 * C.nRegs) + 10 * C.gates.length)) := by
  unfold classInfo
  by_cases h1 : c < 4 * (2 * C.nRegs)
  · simp [h1, stMain]
  by_cases h2 : c < 7 * (2 * C.nRegs)
  · simp [h1, h2, stDet]
  by_cases h3 : c < 15 * (2 * C.nRegs)
  · simp only [h1, h2, h3, ite_false, ite_true, stRelP]
    have := hdiv_add_mod ((c - 7 * (2 * C.nRegs)) / 4) (2 * C.nRegs); omega
  by_cases h4 : c < 19 * (2 * C.nRegs)
  · simp only [h1, h2, h3, h4, ite_false, ite_true, stRelQ]
    have := hdiv_add_mod ((c - 15 * (2 * C.nRegs)) / 2) (2 * C.nRegs); omega
  by_cases h5 : c < 19 * (2 * C.nRegs) + 6 * C.gates.length
  · simp only [h1, h2, h3, h4, h5, ite_false, ite_true, stGate]
    have := hdiv_add_mod ((c - 19 * (2 * C.nRegs)) / 3) C.gates.length; omega
  by_cases h6 : c < 19 * (2 * C.nRegs) + 8 * C.gates.length
  · simp only [h1, h2, h3, h4, h5, h6, ite_false, ite_true, stDelGate0]
    have := hdiv_add_mod (c - (19 * (2 * C.nRegs) + 6 * C.gates.length)) C.gates.length; omega
  by_cases h7 : c < 19 * (2 * C.nRegs) + 10 * C.gates.length
  · simp only [h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true, stDelGate1]
    have := hdiv_add_mod (c - (19 * (2 * C.nRegs) + 8 * C.gates.length)) C.gates.length; omega
  by_cases h8 : c < 25 * (2 * C.nRegs) + 10 * C.gates.length
  · simp only [h1, h2, h3, h4, h5, h6, h7, h8, ite_false, ite_true, stDelRelP]
    have hd1 := hdiv_add_mod ((c - (19 * (2 * C.nRegs) + 10 * C.gates.length)) / 3) (2 * C.nRegs)
    have hd2 := hdiv_add_mod (c - (19 * (2 * C.nRegs) + 10 * C.gates.length)) 3
    omega
  · simp only [h1, h2, h3, h4, h5, h6, h7, h8, ite_false, stDelRelQ]
    have := hdiv_add_mod (c - (25 * (2 * C.nRegs) + 10 * C.gates.length)) (2 * C.nRegs); omega

private theorem detAndGateClasses_sub_numClasses {C : GateCircuit} (hC : C.WF) {c : ℕ}
    (hc : c ∈ detAndGateClasses C) : c < numClasses C := by
  have hmem : c ∈ (compileStreams C).flatMap Prod.snd := by
    simp only [compileStreams, detAndGateClasses, List.flatMap_append, List.mem_append] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  obtain ⟨sr, hsr, hcm⟩ := List.mem_flatMap.mp hmem
  exact (compileStreams_valid hC sr hsr).2.2 c hcm

private theorem detAndGate_bound_of_cover {C : GateCircuit} (hC : C.WF) (s : ℕ) (u : List ℕ)
    (hu : ∀ c ∈ detAndGateClasses C, (compileNetwork C).station c = s → c ∈ u) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤
      (u.map (compileNetwork C).service).sum := by
  rw [sum_map_filter_eq]
  have hndF : ((detAndGateClasses C).filter fun c => (compileNetwork C).station c == s).Nodup :=
    (detAndGateClasses_nodup hC).filter _
  have hsubF : ∀ c ∈ (detAndGateClasses C).filter (fun c => (compileNetwork C).station c == s), c ∈ u := by
    intro c hc; rw [List.mem_filter, beq_iff_eq] at hc; exact hu c hc.1 hc.2
  exact sum_map_le_of_nodup_subset hndF hsubF (compileNetwork C).service

private theorem detAndGate_work_main {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs1 : s < 2 * C.nRegs) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤ 0 := by
  have hle := detAndGate_bound_of_cover hC s [] (fun c hc hst => by
    have hlt := detAndGateClasses_sub_numClasses hC hc
    have hrt := detAndGateClasses_root_ne_none hC hc
    rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
    split_ifs at hst with h1
    · dsimp only [routeRoot] at hrt; rw [if_pos h1] at hrt; exact absurd rfl hrt
    all_goals omega)
  simpa using hle

private theorem detAndGate_work_det {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs1 : ¬ s < 2 * C.nRegs) (hs2 : s < 4 * C.nRegs) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤ 2 := by
  set k := s - 2 * C.nRegs
  have hk : k < 2 * C.nRegs := by omega
  have hle := detAndGate_bound_of_cover hC s [clsDetProbe C 0 k, clsDetProbe C 1 k] (fun c hc hst => by
    have hlt := detAndGateClasses_sub_numClasses hC hc
    have hrt := detAndGateClasses_root_ne_none hC hc
    rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs at hst with h1 h2
    · omega
    · have hkEq : (c - 4 * (2 * C.nRegs)) / 3 = k := by omega
      rcases (show (c - 4 * (2 * C.nRegs)) % 3 = 0 ∨ (c - 4 * (2 * C.nRegs)) % 3 = 1 ∨
          (c - 4 * (2 * C.nRegs)) % 3 = 2 by omega) with h0 | h1' | h2'
      · exfalso; dsimp only [routeRoot] at hrt
        rw [if_neg h1, if_pos h2, if_pos h0] at hrt; exact hrt rfl
      · left; unfold clsDetProbe; omega
      · right; unfold clsDetProbe; omega
    all_goals omega)
  have hi0 := clsDetProbe_info C (by omega : 0 < 2) hk
  have hi1 := clsDetProbe_info C (by omega : 1 < 2) hk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi0.1, compileNetwork_service C hi1.1, hi0.2, hi1.2] at hle
  omega

private theorem detAndGate_work_relP {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs2 : ¬ s < 4 * C.nRegs) (hs3 : s < 8 * C.nRegs) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤
      650 * netE C + 15 := by
  set pk := s - 4 * C.nRegs
  set p := pk / (2 * C.nRegs); set k := pk % (2 * C.nRegs)
  have hK : 0 < 2 * C.nRegs := by omega
  have hp : p < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hk : k < 2 * C.nRegs := Nat.mod_lt pk hK
  have hpk : p * (2 * C.nRegs) + k = pk := hdiv_add_mod pk (2 * C.nRegs)
  have hle := detAndGate_bound_of_cover hC s
    [clsRelPIn C p k 0, clsRelPIn C p k 1, clsRelPIn C p k 2] (fun c hc hst => by
      have hlt := detAndGateClasses_sub_numClasses hC hc
      have hrt := detAndGateClasses_root_ne_none hC hc
      rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs at hst with h1 h2 h3
      · omega
      · omega
      · have hpkEq : (c - 7 * (2 * C.nRegs)) / 4 = pk := by omega
        rcases (show (c - 7 * (2 * C.nRegs)) % 4 = 0 ∨ (c - 7 * (2 * C.nRegs)) % 4 = 1 ∨
            (c - 7 * (2 * C.nRegs)) % 4 = 2 ∨ (c - 7 * (2 * C.nRegs)) % 4 = 3 by omega) with h0 | h1' | h2' | h3'
        · exfalso; dsimp only [routeRoot] at hrt
          rw [if_neg h1, if_neg h2, if_pos h3, if_pos h0] at hrt; exact hrt rfl
        · left; unfold clsRelPIn; omega
        · right; left; unfold clsRelPIn; omega
        · right; right; unfold clsRelPIn; omega
      all_goals omega)
  have hi0 := clsRelPIn_info C hp hk (by omega : 0 < 3)
  have hi1 := clsRelPIn_info C hp hk (by omega : 1 < 3)
  have hi2 := clsRelPIn_info C hp hk (by omega : 2 < 3)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi0.1, compileNetwork_service C hi1.1,
    compileNetwork_service C hi2.1, hi0.2, hi1.2, hi2.2,
    ite_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, ite_false] at hle
  omega

private theorem detAndGate_work_relQ {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs3 : ¬ s < 8 * C.nRegs) (hs4 : s < 12 * C.nRegs) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤
      900 * netE C + 5 := by
  set pk := s - 8 * C.nRegs
  set p := pk / (2 * C.nRegs); set k := pk % (2 * C.nRegs)
  have hK : 0 < 2 * C.nRegs := by omega
  have hp : p < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hk : k < 2 * C.nRegs := Nat.mod_lt pk hK
  have hpk : p * (2 * C.nRegs) + k = pk := hdiv_add_mod pk (2 * C.nRegs)
  have hle := detAndGate_bound_of_cover hC s [clsRelQIn C p k] (fun c hc hst => by
    have hlt := detAndGateClasses_sub_numClasses hC hc
    have hrt := detAndGateClasses_root_ne_none hC hc
    rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs at hst with h1 h2 h3 h4
    · omega
    · omega
    · omega
    · have hpkEq : (c - 15 * (2 * C.nRegs)) / 2 = pk := by omega
      rcases (show (c - 15 * (2 * C.nRegs)) % 2 = 0 ∨ (c - 15 * (2 * C.nRegs)) % 2 = 1 by omega) with h0 | h1'
      · exfalso; dsimp only [routeRoot] at hrt
        rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos h0] at hrt; exact hrt rfl
      · unfold clsRelQIn; omega
    all_goals omega)
  have hi := clsRelQIn_info C hp hk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi.1, hi.2] at hle
  omega

private theorem detAndGate_work_gate {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs4 : ¬ s < 12 * C.nRegs) (hs5 : s < 12 * C.nRegs + 2 * C.gates.length) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤ 31 := by
  set pg := s - 12 * C.nRegs
  have hG : 0 < C.gates.length := by omega
  set p := pg / C.gates.length; set g := pg % C.gates.length
  have hp : p < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hg : g < C.gates.length := Nat.mod_lt pg hG
  have hpg : p * C.gates.length + g = pg := hdiv_add_mod pg C.gates.length
  have hle := detAndGate_bound_of_cover hC s
    [clsGateProbe C p g, clsGateIn0 C p g, clsGateIn1 C p g] (fun c hc hst => by
      have hlt := detAndGateClasses_sub_numClasses hC hc
      rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs at hst with h1 h2 h3 h4 h5
      · omega
      · omega
      · omega
      · omega
      · have hpgEq : (c - 19 * (2 * C.nRegs)) / 3 = pg := by omega
        rcases (show (c - 19 * (2 * C.nRegs)) % 3 = 0 ∨ (c - 19 * (2 * C.nRegs)) % 3 = 1 ∨
            (c - 19 * (2 * C.nRegs)) % 3 = 2 by omega) with h0 | h1' | h2'
        · left; unfold clsGateProbe; omega
        · right; left; unfold clsGateIn0; omega
        · right; right; unfold clsGateIn1; omega
      all_goals omega)
  have hi0 := clsGateProbe_info C hp hg
  have hi1 := clsGateIn0_info C hp hg
  have hi2 := clsGateIn1_info C hp hg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi0.1, compileNetwork_service C hi1.1,
    compileNetwork_service C hi2.1, hi0.2, hi1.2, hi2.2] at hle
  omega

private theorem detAndGate_work_del0 {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs5 : ¬ s < 12 * C.nRegs + 2 * C.gates.length)
    (hs6 : s < 12 * C.nRegs + 4 * C.gates.length) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤
      901 * netE C := by
  set pg := s - (12 * C.nRegs + 2 * C.gates.length)
  have hG : 0 < C.gates.length := by omega
  set p := pg / C.gates.length; set g := pg % C.gates.length
  have hp : p < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hg : g < C.gates.length := Nat.mod_lt pg hG
  have hpg : p * C.gates.length + g = pg := hdiv_add_mod pg C.gates.length
  have hle := detAndGate_bound_of_cover hC s [clsDelGate0 C p g] (fun c hc hst => by
    have hlt := detAndGateClasses_sub_numClasses hC hc
    rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs at hst with h1 h2 h3 h4 h5 h6
    · omega
    · omega
    · omega
    · omega
    · omega
    · unfold clsDelGate0; omega
    all_goals omega)
  have hi := clsDelGate0_info C hp hg
  have hdur := (delGate0Dur_bounds hC hg).2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi.1, hi.2] at hle
  omega

private theorem detAndGate_work_del1 {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs6 : ¬ s < 12 * C.nRegs + 4 * C.gates.length)
    (hs7 : s < 12 * C.nRegs + 6 * C.gates.length) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤
      901 * netE C := by
  set pg := s - (12 * C.nRegs + 4 * C.gates.length)
  have hG : 0 < C.gates.length := by omega
  set p := pg / C.gates.length; set g := pg % C.gates.length
  have hp : p < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hg : g < C.gates.length := Nat.mod_lt pg hG
  have hpg : p * C.gates.length + g = pg := hdiv_add_mod pg C.gates.length
  have hle := detAndGate_bound_of_cover hC s [clsDelGate1 C p g] (fun c hc hst => by
    have hlt := detAndGateClasses_sub_numClasses hC hc
    rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs at hst with h1 h2 h3 h4 h5 h6 h7
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · unfold clsDelGate1; omega
    all_goals omega)
  have hi := clsDelGate1_info C hp hg
  have hdur := (delGate1Dur_bounds hC hg).2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi.1, hi.2] at hle
  omega

private theorem detAndGate_work_delRelP {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs7 : ¬ s < 12 * C.nRegs + 6 * C.gates.length)
    (hs8 : s < 24 * C.nRegs + 6 * C.gates.length) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤
      600 * netE C := by
  set pkj := s - (12 * C.nRegs + 6 * C.gates.length)
  set pk := pkj / 3; set j := pkj % 3
  have hK : 0 < 2 * C.nRegs := by omega
  have hj : j < 3 := by omega
  set p := pk / (2 * C.nRegs); set k := pk % (2 * C.nRegs)
  have hp : p < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hk : k < 2 * C.nRegs := Nat.mod_lt pk hK
  have hpk : p * (2 * C.nRegs) + k = pk := hdiv_add_mod pk (2 * C.nRegs)
  have hle := detAndGate_bound_of_cover hC s [clsDelRelP C p k j] (fun c hc hst => by
    have hlt := detAndGateClasses_sub_numClasses hC hc
    rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs at hst with h1 h2 h3 h4 h5 h6 h7 h8
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · unfold clsDelRelP; omega
    · omega)
  have hi := clsDelRelP_info C hp hk hj
  have hdur := (delRelPDur_bounds hC hk j).2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi.1, hi.2] at hle
  omega

private theorem detAndGate_work_delRelQ {C : GateCircuit} (hC : C.WF) {s : ℕ}
    (hs8 : ¬ s < 24 * C.nRegs + 6 * C.gates.length) (hs9 : s < numStations C) :
    ((detAndGateClasses C).map fun c =>
      if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤
      50 * netE C := by
  set pk := s - (24 * C.nRegs + 6 * C.gates.length)
  have hK : 0 < 2 * C.nRegs := by unfold numStations at hs9; omega
  set p := pk / (2 * C.nRegs); set k := pk % (2 * C.nRegs)
  have hp : p < 2 := Nat.div_lt_of_lt_mul (by unfold numStations at hs9; omega)
  have hk : k < 2 * C.nRegs := Nat.mod_lt pk hK
  have hpk : p * (2 * C.nRegs) + k = pk := hdiv_add_mod pk (2 * C.nRegs)
  have hle := detAndGate_bound_of_cover hC s [clsDelRelQ C p k] (fun c hc hst => by
    have hlt := detAndGateClasses_sub_numClasses hC hc
    rw [compileNetwork_station C hlt, classInfo_fst_eq] at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs at hst with h1 h2 h3 h4 h5 h6 h7 h8
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · unfold clsDelRelQ; omega)
  have hi := clsDelRelQ_info C hp hk
  have hdur := (delRelQDur_bounds hC hk).2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    compileNetwork_service C hi.1, hi.2] at hle
  omega

/-- Exact nominal load bound `100 * N.work s ≤ 89 * N.period` for every station `s`. -/
theorem compileNetwork_work_bound {C : GateCircuit} (hC : C.WF) (s : ℕ) :
    100 * (compileNetwork C).work s ≤ 89 * (compileNetwork C).period := by
  have he := netE_ge C
  rw [compileNetwork_period, work_split_streams C s]
  dsimp only
  rw [dataStreams_work_le C s, relPProbeStreams_work C s, relQProbeStreams_work C s]
  by_cases hs1 : s < 2 * C.nRegs
  · have := detAndGate_work_main hC hs1
    rw [if_pos hs1, if_pos hs1, if_pos hs1]; omega
  by_cases hs2 : s < 4 * C.nRegs
  · have := detAndGate_work_det hC hs1 hs2
    rw [if_neg hs1, if_pos hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_neg (by omega)]; omega
  by_cases hs3 : s < 8 * C.nRegs
  · have := detAndGate_work_relP hC hs2 hs3
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_pos ⟨by omega, hs3⟩, if_neg hs1, if_neg (by omega)]; omega
  by_cases hs4 : s < 12 * C.nRegs
  · have := detAndGate_work_relQ hC hs3 hs4
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_pos ⟨by omega, hs4⟩]; omega
  by_cases hs5 : s < 12 * C.nRegs + 2 * C.gates.length
  · have := detAndGate_work_gate hC hs4 hs5
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_neg (by omega)]; omega
  by_cases hs6 : s < 12 * C.nRegs + 4 * C.gates.length
  · have := detAndGate_work_del0 hC hs5 hs6
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_neg (by omega)]; omega
  by_cases hs7 : s < 12 * C.nRegs + 6 * C.gates.length
  · have := detAndGate_work_del1 hC hs6 hs7
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_neg (by omega)]; omega
  by_cases hs8 : s < 24 * C.nRegs + 6 * C.gates.length
  · have := detAndGate_work_delRelP hC hs7 hs8
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_neg (by omega)]; omega
  by_cases hs9 : s < numStations C
  · have := detAndGate_work_delRelQ hC hs8 hs9
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_neg (by omega)]; omega
  · have h0 : ((detAndGateClasses C).map fun c =>
        if (compileNetwork C).station c == s then (compileNetwork C).service c else 0).sum ≤ 0 := by
      have hle := detAndGate_bound_of_cover hC s [] (fun c hc hst => by
        have hlt := detAndGateClasses_sub_numClasses hC hc
        rw [compileNetwork_station C hlt] at hst
        have hstLt := classInfo_station_lt C hlt
        omega)
      simpa using hle
    unfold numStations at hs9
    rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg (by omega), if_neg hs1, if_neg (by omega)]; omega

/-- Every well-formed `GateCircuit` compiles to an admissible `Challenge.Network`
with positive scale, positive services, valid period-18 routes, and exact nominal
load `≤ 89/100` at every station. -/
theorem compileNetwork_admissible {C : GateCircuit} (hC : C.WF) :
    (compileNetwork C).admissible = true := by
  have he := netE_ge C
  unfold Network.admissible
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by unfold compileNetwork; omega, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    simp only [compileNetwork, List.mem_map, List.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact classInfo_service_pos hC hc
  · intro sr hsr
    obtain ⟨ht, hne, hall⟩ := compileStreams_valid hC sr hsr
    simp only [compileNetwork_period, compileNetwork_classes_len]
    exact ⟨⟨ht, hne⟩, hall⟩
  · intro s _
    exact compileNetwork_work_bound hC s

/-! ### 9. Exact station list `stations = List.range (numStations C)` -/

private theorem mono_lt_ite (cut bound : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ {a b}, a ≤ b → b < cut → f a ≤ f b)
    (hg : ∀ {a b}, a ≤ b → cut ≤ a → g a ≤ g b)
    (hf_le : ∀ {a}, a < cut → f a ≤ bound)
    (hg_ge : ∀ {b}, cut ≤ b → bound ≤ g b) :
    ∀ {a b}, a ≤ b → (if a < cut then f a else g a) ≤ (if b < cut then f b else g b) := by
  intro a b hab
  by_cases ha : a < cut <;> by_cases hb : b < cut
  · simp only [ha, hb, ite_true]; exact hf hab hb
  · simp only [ha, hb, ite_true, ite_false]; exact Nat.le_trans (hf_le ha) (hg_ge (by omega))
  · omega
  · simp only [ha, hb, ite_false]; exact hg hab (by omega)

private theorem ge_lt_ite (cut bound : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ {x}, x < cut → bound ≤ f x) (hg : ∀ {x}, cut ≤ x → bound ≤ g x)
    (x : ℕ) : bound ≤ if x < cut then f x else g x := by
  by_cases hx : x < cut
  · simp only [hx, ite_true]; exact hf hx
  · simp only [hx, ite_false]; exact hg (by omega)

private theorem eraseDups_pairwise_lt (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    l.eraseDups.Pairwise (· < ·) := by
  match l with
  | [] => simp
  | a :: as =>
    rw [List.pairwise_cons] at h
    rw [List.eraseDups_cons, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.mem_eraseDups, List.mem_filter] at hx
      have hle := h.1 x hx.1
      have hne : x ≠ a := by simpa using hx.2
      omega
    · exact eraseDups_pairwise_lt _ (h.2.filter _)
termination_by l.length
decreasing_by simp_wf; exact List.length_filter_le _ _

theorem compileNetwork_stations (C : GateCircuit) :
    (compileNetwork C).stations = List.range (numStations C) := by
  have hmono : ∀ a b, a ≤ b → b < numClasses C → (classInfo C a).1 ≤ (classInfo C b).1 := by
    let g8 : ℕ → ℕ := fun c => 24 * C.nRegs + 6 * C.gates.length + (c - (25 * (2 * C.nRegs) + 10 * C.gates.length))
    let g7 : ℕ → ℕ := fun c => if c < 25 * (2 * C.nRegs) + 10 * C.gates.length then
      12 * C.nRegs + 6 * C.gates.length + (c - (19 * (2 * C.nRegs) + 10 * C.gates.length)) else g8 c
    let g6 : ℕ → ℕ := fun c => if c < 19 * (2 * C.nRegs) + 10 * C.gates.length then
      12 * C.nRegs + 4 * C.gates.length + (c - (19 * (2 * C.nRegs) + 8 * C.gates.length)) else g7 c
    let g5 : ℕ → ℕ := fun c => if c < 19 * (2 * C.nRegs) + 8 * C.gates.length then
      12 * C.nRegs + 2 * C.gates.length + (c - (19 * (2 * C.nRegs) + 6 * C.gates.length)) else g6 c
    let g4 : ℕ → ℕ := fun c => if c < 19 * (2 * C.nRegs) + 6 * C.gates.length then
      12 * C.nRegs + (c - 19 * (2 * C.nRegs)) / 3 else g5 c
    let g3 : ℕ → ℕ := fun c => if c < 19 * (2 * C.nRegs) then
      8 * C.nRegs + (c - 15 * (2 * C.nRegs)) / 2 else g4 c
    let g2 : ℕ → ℕ := fun c => if c < 15 * (2 * C.nRegs) then
      4 * C.nRegs + (c - 7 * (2 * C.nRegs)) / 4 else g3 c
    let g1 : ℕ → ℕ := fun c => if c < 7 * (2 * C.nRegs) then
      2 * C.nRegs + (c - 4 * (2 * C.nRegs)) / 3 else g2 c
    let g0 : ℕ → ℕ := fun c => if c < 4 * (2 * C.nRegs) then c / 4 else g1 c
    have hg8_ge : ∀ x, 24 * C.nRegs + 6 * C.gates.length ≤ g8 x := fun _ => by dsimp only [g8]; omega
    have hg7_ge : ∀ x, 12 * C.nRegs + 6 * C.gates.length ≤ g7 x :=
      ge_lt_ite _ _ _ g8 (fun _ => by omega) (fun {x} _ => by have := hg8_ge x; omega)
    have hg6_ge : ∀ x, 12 * C.nRegs + 4 * C.gates.length ≤ g6 x :=
      ge_lt_ite _ _ _ g7 (fun _ => by omega) (fun {x} _ => by have := hg7_ge x; omega)
    have hg5_ge : ∀ x, 12 * C.nRegs + 2 * C.gates.length ≤ g5 x :=
      ge_lt_ite _ _ _ g6 (fun _ => by omega) (fun {x} _ => by have := hg6_ge x; omega)
    have hg4_ge : ∀ x, 12 * C.nRegs ≤ g4 x :=
      ge_lt_ite _ _ _ g5 (fun _ => by omega) (fun {x} _ => by have := hg5_ge x; omega)
    have hg3_ge : ∀ x, 8 * C.nRegs ≤ g3 x :=
      ge_lt_ite _ _ _ g4 (fun _ => by omega) (fun {x} _ => by have := hg4_ge x; omega)
    have hg2_ge : ∀ x, 4 * C.nRegs ≤ g2 x :=
      ge_lt_ite _ _ _ g3 (fun _ => by omega) (fun {x} _ => by have := hg3_ge x; omega)
    have hg1_ge : ∀ x, 2 * C.nRegs ≤ g1 x :=
      ge_lt_ite _ _ _ g2 (fun _ => by omega) (fun {x} _ => by have := hg2_ge x; omega)
    have hg8 : ∀ {a b}, a ≤ b → g8 a ≤ g8 b := fun hab => by dsimp only [g8]; omega
    have hg7 : ∀ {a b}, a ≤ b → g7 a ≤ g7 b :=
      mono_lt_ite (25 * (2 * C.nRegs) + 10 * C.gates.length) (24 * C.nRegs + 6 * C.gates.length)
        (fun c => 12 * C.nRegs + 6 * C.gates.length + (c - (19 * (2 * C.nRegs) + 10 * C.gates.length))) g8
        (fun h _ => by omega) (fun h _ => hg8 h) (fun hx => by omega) (fun {x} _ => hg8_ge x)
    have hg6 : ∀ {a b}, a ≤ b → g6 a ≤ g6 b :=
      mono_lt_ite (19 * (2 * C.nRegs) + 10 * C.gates.length) (12 * C.nRegs + 6 * C.gates.length)
        (fun c => 12 * C.nRegs + 4 * C.gates.length + (c - (19 * (2 * C.nRegs) + 8 * C.gates.length))) g7
        (fun h _ => by omega) (fun h _ => hg7 h) (fun hx => by omega) (fun {x} _ => hg7_ge x)
    have hg5 : ∀ {a b}, a ≤ b → g5 a ≤ g5 b :=
      mono_lt_ite (19 * (2 * C.nRegs) + 8 * C.gates.length) (12 * C.nRegs + 4 * C.gates.length)
        (fun c => 12 * C.nRegs + 2 * C.gates.length + (c - (19 * (2 * C.nRegs) + 6 * C.gates.length))) g6
        (fun h _ => by omega) (fun h _ => hg6 h) (fun hx => by omega) (fun {x} _ => hg6_ge x)
    have hg4 : ∀ {a b}, a ≤ b → g4 a ≤ g4 b :=
      mono_lt_ite (19 * (2 * C.nRegs) + 6 * C.gates.length) (12 * C.nRegs + 2 * C.gates.length)
        (fun c => 12 * C.nRegs + (c - 19 * (2 * C.nRegs)) / 3) g5
        (fun h _ => by omega) (fun h _ => hg5 h) (fun hx => by omega) (fun {x} _ => hg5_ge x)
    have hg3 : ∀ {a b}, a ≤ b → g3 a ≤ g3 b :=
      mono_lt_ite (19 * (2 * C.nRegs)) (12 * C.nRegs)
        (fun c => 8 * C.nRegs + (c - 15 * (2 * C.nRegs)) / 2) g4
        (fun h _ => by omega) (fun h _ => hg4 h) (fun hx => by omega) (fun {x} _ => hg4_ge x)
    have hg2 : ∀ {a b}, a ≤ b → g2 a ≤ g2 b :=
      mono_lt_ite (15 * (2 * C.nRegs)) (8 * C.nRegs)
        (fun c => 4 * C.nRegs + (c - 7 * (2 * C.nRegs)) / 4) g3
        (fun h _ => by omega) (fun h _ => hg3 h) (fun hx => by omega) (fun {x} _ => hg3_ge x)
    have hg1 : ∀ {a b}, a ≤ b → g1 a ≤ g1 b :=
      mono_lt_ite (7 * (2 * C.nRegs)) (4 * C.nRegs)
        (fun c => 2 * C.nRegs + (c - 4 * (2 * C.nRegs)) / 3) g2
        (fun h _ => by omega) (fun h _ => hg2 h) (fun hx => by omega) (fun {x} _ => hg2_ge x)
    have hg0 : ∀ {a b}, a ≤ b → g0 a ≤ g0 b :=
      mono_lt_ite (4 * (2 * C.nRegs)) (2 * C.nRegs)
        (fun c => c / 4) g1
        (fun h _ => by omega) (fun h _ => hg1 h) (fun hx => by omega) (fun {x} _ => hg1_ge x)
    intro a b hab _
    rw [classInfo_fst_eq, classInfo_fst_eq]
    exact hg0 hab
  have hsurj : ∀ s < numStations C, ∃ c < numClasses C, (classInfo C c).1 = s := by
    intro s hs
    by_cases hs1 : s < 2 * C.nRegs
    · exact ⟨clsP C s, (clsP_info C hs1).1, by rw [(clsP_info C hs1).2]; rfl⟩
    by_cases hs2 : s < 4 * C.nRegs
    · exact ⟨clsDetC C (s - 2 * C.nRegs), (clsDetC_info C (by omega)).1,
        by rw [(clsDetC_info C (by omega)).2]; simp [stDet]; omega⟩
    by_cases hs3 : s < 8 * C.nRegs
    · set pk := s - 4 * C.nRegs
      have hK : 0 < 2 * C.nRegs := by omega
      have hp : pk / (2 * C.nRegs) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hk : pk % (2 * C.nRegs) < 2 * C.nRegs := Nat.mod_lt pk hK
      have h := clsRelPProbe_info C hp hk
      refine ⟨clsRelPProbe C (pk / (2 * C.nRegs)) (pk % (2 * C.nRegs)), h.1, ?_⟩
      rw [h.2]; dsimp only [stRelP]; have := hdiv_add_mod pk (2 * C.nRegs); omega
    by_cases hs4 : s < 12 * C.nRegs
    · set pk := s - 8 * C.nRegs
      have hK : 0 < 2 * C.nRegs := by omega
      have hp : pk / (2 * C.nRegs) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hk : pk % (2 * C.nRegs) < 2 * C.nRegs := Nat.mod_lt pk hK
      have h := clsRelQProbe_info C hp hk
      refine ⟨clsRelQProbe C (pk / (2 * C.nRegs)) (pk % (2 * C.nRegs)), h.1, ?_⟩
      rw [h.2]; dsimp only [stRelQ]; have := hdiv_add_mod pk (2 * C.nRegs); omega
    by_cases hs5 : s < 12 * C.nRegs + 2 * C.gates.length
    · set pg := s - 12 * C.nRegs
      have hG : 0 < C.gates.length := by omega
      have hp : pg / C.gates.length < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hg : pg % C.gates.length < C.gates.length := Nat.mod_lt pg hG
      have h := clsGateProbe_info C hp hg
      refine ⟨clsGateProbe C (pg / C.gates.length) (pg % C.gates.length), h.1, ?_⟩
      rw [h.2]; dsimp only [stGate]; have := hdiv_add_mod pg C.gates.length; omega
    by_cases hs6 : s < 12 * C.nRegs + 4 * C.gates.length
    · set pg := s - (12 * C.nRegs + 2 * C.gates.length)
      have hG : 0 < C.gates.length := by omega
      have hp : pg / C.gates.length < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hg : pg % C.gates.length < C.gates.length := Nat.mod_lt pg hG
      have h := clsDelGate0_info C hp hg
      refine ⟨clsDelGate0 C (pg / C.gates.length) (pg % C.gates.length), h.1, ?_⟩
      rw [h.2]; dsimp only [stDelGate0]; have := hdiv_add_mod pg C.gates.length; omega
    by_cases hs7 : s < 12 * C.nRegs + 6 * C.gates.length
    · set pg := s - (12 * C.nRegs + 4 * C.gates.length)
      have hG : 0 < C.gates.length := by omega
      have hp : pg / C.gates.length < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hg : pg % C.gates.length < C.gates.length := Nat.mod_lt pg hG
      have h := clsDelGate1_info C hp hg
      refine ⟨clsDelGate1 C (pg / C.gates.length) (pg % C.gates.length), h.1, ?_⟩
      rw [h.2]; dsimp only [stDelGate1]; have := hdiv_add_mod pg C.gates.length; omega
    by_cases hs8 : s < 24 * C.nRegs + 6 * C.gates.length
    · set pkj := s - (12 * C.nRegs + 6 * C.gates.length)
      set pk := pkj / 3; set j := pkj % 3
      have hK : 0 < 2 * C.nRegs := by omega
      have hp : pk / (2 * C.nRegs) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hk : pk % (2 * C.nRegs) < 2 * C.nRegs := Nat.mod_lt pk hK
      have h := clsDelRelP_info C hp hk (by omega : j < 3)
      refine ⟨clsDelRelP C (pk / (2 * C.nRegs)) (pk % (2 * C.nRegs)) j, h.1, ?_⟩
      rw [h.2]; dsimp only [stDelRelP]
      have := hdiv_add_mod pk (2 * C.nRegs); have := hdiv_add_mod pkj 3; omega
    · set pk := s - (24 * C.nRegs + 6 * C.gates.length)
      have hK : 0 < 2 * C.nRegs := by unfold numStations at hs; omega
      have hp : pk / (2 * C.nRegs) < 2 := Nat.div_lt_of_lt_mul (by unfold numStations at hs; omega)
      have hk : pk % (2 * C.nRegs) < 2 * C.nRegs := Nat.mod_lt pk hK
      have h := clsDelRelQ_info C hp hk
      refine ⟨clsDelRelQ C (pk / (2 * C.nRegs)) (pk % (2 * C.nRegs)), h.1, ?_⟩
      rw [h.2]; dsimp only [stDelRelQ]; have := hdiv_add_mod pk (2 * C.nRegs); omega
  have hsorted : ∀ (n : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ x, x ∈ l ↔ x < n) →
      l = List.range n := by
    intro n
    induction n with
    | zero =>
      intro l _ hmem
      cases l with
      | nil => rfl
      | cons a t => exfalso; have := (hmem a).mp List.mem_cons_self; omega
    | succ n ih =>
      intro l hpw hmem
      cases l with
      | nil => exfalso; exact absurd ((hmem 0).mpr (Nat.zero_lt_succ n)) (by simp)
      | cons a t =>
        rw [List.pairwise_cons] at hpw
        have ha0 : a = 0 := by
          have h0mem : 0 ∈ a :: t := (hmem 0).mpr (Nat.zero_lt_succ n)
          rcases List.mem_cons.mp h0mem with rfl | h0t
          · rfl
          · have := hpw.1 0 h0t; omega
        subst ha0
        have htShift : t.map (· - 1) = List.range n := by
          apply ih (t.map (· - 1))
          · rw [List.pairwise_map]
            exact hpw.2.imp_of_mem fun {x y} hx hy hxy => by
              have hx0 := hpw.1 x hx; have hy0 := hpw.1 y hy; omega
          · intro x
            rw [List.mem_map]
            constructor
            · rintro ⟨y, hy, rfl⟩
              have hy0 := hpw.1 y hy
              have hylt := (hmem y).mp (List.mem_cons_of_mem _ hy)
              omega
            · intro hx
              have hmemS : x + 1 ∈ 0 :: t := (hmem (x + 1)).mpr (by omega)
              rcases List.mem_cons.mp hmemS with h | h
              · omega
              · exact ⟨x + 1, h, by omega⟩
        rw [List.range_succ_eq_map]
        congr 1
        have hback : t = (t.map (· - 1)).map (· + 1) := by
          rw [List.map_map]
          have hcomp : ∀ y ∈ t, (y - 1) + 1 = y := fun y hy => by have := hpw.1 y hy; omega
          simpa [Function.comp_def] using (List.map_congr_left hcomp).symm
        rw [hback, htShift]
  set raw := (compileNetwork C).2.1.map Prod.fst
  have hrawPW : raw.Pairwise (· ≤ ·) := by
    have hrawEq : raw = (List.range (numClasses C)).map (fun c => (classInfo C c).1) := by
      simp [raw, compileNetwork, List.map_map]
    rw [hrawEq, List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab =>
      hmono a b (Nat.le_of_lt hab) (List.mem_range.mp hb)
  have herasePW : raw.eraseDups.Pairwise (· < ·) := eraseDups_pairwise_lt raw hrawPW
  have heraseMem : ∀ s, s ∈ raw.eraseDups ↔ s < numStations C := by
    intro s
    rw [List.mem_eraseDups]
    simp only [raw, compileNetwork, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact classInfo_station_lt C hc
    · exact hsurj s
  exact hsorted (numStations C) raw.eraseDups herasePW heraseMem

/-! ### 10. Admissibility witness on a real compiled 1-register network -/

private def testCompiledProg : FinProg := ⟨1, [.inc 0 1, .halt], 0⟩

private theorem testCompiledProg_wf : testCompiledProg.WF := by
  refine ⟨by decide, by decide, ?_⟩
  intro l hl
  rcases (show l = 0 ∨ l = 1 by simp [testCompiledProg] at hl; omega) with rfl | rfl <;>
    simp [testCompiledProg, FinProg.prog]

example : (compileNetwork (lowerSLP (controllerSLP testCompiledProg))).admissible = true :=
  compileNetwork_admissible
    (controllerCircuit_correct testCompiledProg testCompiledProg_wf false
      (allZeroState _) (stateWF_allZero _) (fun _ => rfl) (fun _ _ => false)).1

#print axioms compileNetwork_admissible
#print axioms compileNetwork_stations

end QueueCircuit
