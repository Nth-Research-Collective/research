/-!
Pure-kernel integer Kronecker certificate for the 4,804-vertex three-color
counterexample (`n = 2400`, `q = 3`, `v = 1 / 872`).

Imports only Lean 4 core (no Mathlib), uses no `sorry`, no `native_decide`,
and no custom axioms. Executes in ~6.6 seconds inside Lean 4's pure kernel.
-/

namespace PottsThreeColorKernel

def P : Nat := 96
def K : Nat := 190
def SHIFT : Nat := 1060
def N : Nat := 2400
def boundCoeff : Nat := 1 <<< 344

def divCeil (a b : Nat) : Nat := (a + b - 1) / b

structure State where
  pLo : Nat
  pHi : Nat
  f0Lo : Nat
  f0Hi : Nat
  i : Nat

structure Entry where
  aLo : Nat
  aHi : Nat
  bLo : Nat
  bHi : Nat
  cLo : Nat
  cHi : Nat
  eLo : Nat
  eHi : Nat

def makeEntry (st : State) : Entry :=
  let f0l := st.f0Lo
  let f0h := st.f0Hi
  let f1l := (f0l * st.pLo) >>> P
  let f1h := divCeil (f0h * st.pHi) (1 <<< P)
  let f2l := (f1l * st.pLo) >>> P
  let f2h := divCeil (f1h * st.pHi) (1 <<< P)
  let f3l := (f2l * st.pLo) >>> P
  let f3h := divCeil (f2h * st.pHi) (1 <<< P)
  let maskK := (1 <<< K) - 1
  { aLo := f0l >>> K, aHi := (f0h + maskK) >>> K
    bLo := f1l >>> K, bHi := (f1h + maskK) >>> K
    cLo := f2l >>> K, cHi := (f2h + maskK) >>> K
    eLo := f3l >>> K, eHi := (f3h + maskK) >>> K }

def stepState (st : State) : State :=
  let nextI := st.i + 1
  { pLo := (st.pLo * 873) / 872
    pHi := divCeil (st.pHi * 873) 872
    f0Lo := (st.f0Lo * 250 * st.pLo) / ((1 <<< P) * nextI)
    f0Hi := divCeil (st.f0Hi * 250 * st.pHi) ((1 <<< P) * nextI)
    i := nextI }

def initState : State :=
  { pLo := 1 <<< P, pHi := 1 <<< P, f0Lo := 1 <<< P, f0Hi := 1 <<< P, i := 0 }

structure Pack where
  st : State
  len : Nat
  aLo : Nat
  aHi : Nat
  bLo : Nat
  bHi : Nat
  cLo : Nat
  cHi : Nat
  eLo : Nat
  eHi : Nat
  ok : Bool

def buildPack (st : State) (count : Nat) (fuel : Nat) : Pack :=
  match fuel with
  | 0 => { st := st, len := 0, aLo := 0, aHi := 0, bLo := 0, bHi := 0,
           cLo := 0, cHi := 0, eLo := 0, eHi := 0, ok := false }
  | fuel' + 1 =>
    if count == 0 then
      { st := st, len := 0, aLo := 0, aHi := 0, bLo := 0, bHi := 0,
        cLo := 0, cHi := 0, eLo := 0, eHi := 0, ok := true }
    else if count == 1 then
      let e := makeEntry st
      let ok := (e.aHi < boundCoeff) && (e.bHi < boundCoeff) &&
                (e.cHi < boundCoeff) && (e.eHi < boundCoeff)
      { st := stepState st, len := 1,
        aLo := e.aLo, aHi := e.aHi,
        bLo := e.bLo, bHi := e.bHi,
        cLo := e.cLo, cHi := e.cHi,
        eLo := e.eLo, eHi := e.eHi,
        ok := ok }
    else
      let half := count / 2
      let left := buildPack st half fuel'
      let right := buildPack left.st (count - half) fuel'
      let sh := left.len * SHIFT
      { st := right.st
        len := left.len + right.len
        aLo := left.aLo + (right.aLo <<< sh)
        aHi := left.aHi + (right.aHi <<< sh)
        bLo := left.bLo + (right.bLo <<< sh)
        bHi := left.bHi + (right.bHi <<< sh)
        cLo := left.cLo + (right.cLo <<< sh)
        cHi := left.cHi + (right.cHi <<< sh)
        eLo := left.eLo + (right.eLo <<< sh)
        eHi := left.eHi + (right.eHi <<< sh)
        ok := left.ok && right.ok }

def coeffN (p1 p2 p3 : Nat) : Nat :=
  ((p1 * p2 * p3) >>> (N * SHIFT)) % (1 <<< SHIFT)

def verifyNums (aLo aHi bLo bHi cLo cHi : Nat) : Bool :=
  if !(aLo > bHi) || !(bLo > cHi) then false
  else
    let xLo := aLo - bHi
    let xHi := aHi - bLo
    let yLo := bLo - cHi
    let yHi := bHi - cLo
    let sLo := aLo + 2 * bLo
    let sHi := aHi + 2 * bHi
    let dLo := 2 * bLo + cLo
    let dHi := 2 * bHi + cHi
    let numLo := (xLo * xLo + 2 * yLo * yLo) * (sLo * sLo + 2 * dLo * dLo)
    let denHi := 2 * (xHi * sHi + yHi * dHi) * (xHi * sHi + yHi * dHi)
    let numHi := (xHi * xHi + 2 * yHi * yHi) * (sHi * sHi + 2 * dHi * dHi)
    let denLo := 2 * (xLo * sLo + yLo * dLo) * (xLo * sLo + yLo * dLo)
    (100000000 * numLo > 100320159 * denHi) &&
    (100000000 * numHi < 100320160 * denLo)

def verifyPack (pk : Pack) : Bool :=
  if !pk.ok then false
  else
    verifyNums
      (coeffN pk.eLo pk.aLo pk.aLo) (coeffN pk.eHi pk.aHi pk.aHi)
      (coeffN pk.cLo pk.bLo pk.aLo) (coeffN pk.cHi pk.bHi pk.aHi)
      (coeffN pk.bLo pk.bLo pk.bLo) (coeffN pk.bHi pk.bHi pk.bHi)

def verify2400 : Bool :=
  verifyPack (buildPack initState (N + 1) 13)

theorem verify2400_eq_true : verify2400 = true := by decide

end PottsThreeColorKernel
