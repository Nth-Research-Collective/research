import QueueInput
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace FossHalfLoad

open MeasureTheory
open scoped ENNReal

noncomputable section

def fillWork (w : List ℝ) (y : ℝ) : ℝ :=
  (w.map (fun u => max 0 (y - u))).sum

def waterLevel (ρ t : ℝ) (w : List ℝ) : ℝ :=
  sInf {y : ℝ | ρ * t ≤ fillWork w y}

def fluidAdvance (ρ t : ℝ) (w : List ℝ) : List ℝ :=
  let y := waterLevel ρ t w
  w.map (fun u => max (max u y) t - t)

def fluidInsert (z : ℝ) : List ℝ → List ℝ
  | [] => []
  | w :: ws => ((w + z) :: ws).insertionSort (· ≤ ·)

/-- Jobs are listed from oldest to youngest. Append time zero as the end of
    the youngest job's fluid interval, not as an extra job. -/
def fluidRun (ρ : ℝ) : List (ℝ × ℝ) → List ℝ → List ℝ
  | [], w => w
  | (a, z) :: jobs, w =>
    let nextAge := (jobs.headD (0, 0)).1
    fluidRun ρ jobs (fluidAdvance ρ (a - nextAge) (fluidInsert z w))

abbrev MarkVector (j : ℕ) := Fin j → ℝ × ℝ

def fluidDelay (s : ℕ) (ρ : ℝ) {j : ℕ} (v : MarkVector j) : ℝ :=
  (fluidRun ρ (List.ofFn v) (List.replicate s 0)).headD 0

def admissibleMarks {j : ℕ} (v : MarkVector j) : Prop :=
  StrictAnti (fun i => (v i).1) ∧ ∀ i, 0 < (v i).1 ∧ 0 < (v i).2

def fluidCoefficient (s : ℕ) (ρ α : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ v : MarkVector j,
    Set.indicator {v | admissibleMarks v ∧ 1 < fluidDelay s ρ v}
      (fun v => ∏ i : Fin j, ENNReal.ofReal (α * (v i).2 ^ (-α - 1))) v
      ∂(volume : Measure (MarkVector j))

end

end FossHalfLoad
