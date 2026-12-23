# Lean 4 Formalization of `Challenge.frozen`

Standalone Lake project (Lean 4.32.2, Mathlib `v4.32.2`) formalizing Theorems 1 and 2 of the paper.

## Frozen specification files

- `QueueInput.lean` (`470c5a7739d38284e7fcc763e899f34a9e1baafbe5ee5f871185e96d1fb9605d`)
- `Fluid.lean` (`2ffb00babbcba045de0d75966a1cb50d88dc8dd83f0618a7b8ebf0f8bce1afce`)
- `Critical.lean` (`b3c83ad820d90f08ce733d1690b766adee74e2a90a5de9ef4642efcafd01a0df`)
- `Challenge.lean` (`361e7591c573c88d154225f295564f31b20b5ffbf286d2307b87ed50f99ed22b`)

## Build and check

```sh
lake build Challenge
lake build Verify
lake build InputWitness
```

Expected output for `Verify.lean`:

```text
'Solution.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

with zero `sorry`, zero custom axioms, and zero overrides across all 36 non-frozen modules.

## Module summary

- **Specification (4)**: `QueueInput`, `Fluid`, `Critical`, `Challenge`.
- **Nondegenerate domain witnesses (1)**: `InputWitness`.
- **Queue foundations and stationarity (8)**: `Correspondence`, `QueueOrder`, `QueueError`, `QueueLimit`, `EnvelopeIntervals`, `EnvelopePath`, `EmptyPastBound`, `StationaryLimit`.
- **Fluid map, rank comparisons, and regular variation (7)**: `DefinitionChecks`, `RankComparison`, `FluidPath`, `FluidCoeffTwo`, `FluidCoeffProps`, `TailBounds`, `HalfLoadBridge`.
- **Envelope, coarse marks, noninteger and bounded-age limits (6)**: `EnvelopeProb`, `CoarseMarks`, `PrescribedMarks`, `PrescribedMarksInt`, `NonintegerTails`, `BoundedAges`.
- **Critical limit law, moments, and finite-horizon queue limit (8)**: `CriticalMoments`, `CriticalMomentsStable`, `CriticalLawExist`, `CriticalLawStableExist`, `CriticalQueue`, `CriticalQueueBand`, `CriticalCharFun`, `CriticalQueueLimit`.
- **Long ages and five-regime summation (5)**: `LongAgesWeights`, `LongAgesLower`, `LongAgesUpper`, `SummationBands`, `Summation`.
- **Final theorem assembly and verification (2)**: `Solution`, `Verify`.
