import HeadBounds

open GraphBalancing

namespace BoundsCheck

theorem heavy_thresholds : h lo = 0 ∧ h hi = 1 ∧
    h (half - s) = half ∧ h (half + s) = half := by decide +kernel

theorem medium_thresholds : medium half (1 / 20) = 0 ∧
    48 / 1000 < medium half (501 / 10000) ∧ medium half (19 / 20) = 1 := by decide +kernel

#print axioms heavy_thresholds
#print axioms medium_thresholds

end BoundsCheck
