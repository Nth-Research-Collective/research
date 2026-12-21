import MediumOverhang

open GraphBalancing SlotGeometry

namespace MediumOverhangCheck

def w (i : Fin 3) : ℚ := if i = 0 then 19 / 20 else half
def x (a : ℚ) (i : Fin 3) : ℚ := if i = 0 then 7 / 10 else a

theorem feasible_critical : LocalLP w (x (3 / 50)) := by
  constructor <;> decide +kernel

theorem feasible_large : LocalLP w (x (3 / 25)) := by
  constructor <;> decide +kernel

-- The medium jobs tie at the second peak. The strict cut excludes both.
theorem tied_medium_crossing :
    let y := newLen w (x (3 / 50))
    let m := peak w y 1
    cut w y half < 1 ∧ 1 < cut w y smallCut ∧ cut w y smallCut - 1 < 48 / 1000 ∧
      m = half ∧ cut w y m < 1 ∧ 1 < mass w y m ∧ mediumUnder w y m = 0 := by
  decide +kernel

theorem large_crossing :
    let y := newLen w (x (3 / 25))
    cut w y half < 1 ∧ 48 / 1000 ≤ cut w y smallCut - 1 ∧ peak w y 1 = half := by
  decide +kernel

#print axioms tied_medium_crossing
#print axioms large_crossing

end MediumOverhangCheck
