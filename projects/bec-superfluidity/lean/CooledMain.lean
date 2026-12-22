import ChallengeCooled
import SoftLemmasCool
import HardBridge

/-! Proofs of the two statements in `ChallengeCooled`. -/

namespace Bec.Cooled

theorem productCooled : ChallengeCooled.productCooled := by
  intro X _ _ hard w U v hU hw hs hd x y u _ _ hy
  exact Bec.Soft.product_cooled hard w U v hU hw hs hd x y u hy

theorem hardCoreUnified : ChallengeCooled.hardCoreUnified :=
  fun d L t μ β ht hβ hn => Bec.HardBridge.hardCore_unified d L t μ β ht hβ hn

end Bec.Cooled

#print axioms Bec.Cooled.productCooled
#print axioms Bec.Cooled.hardCoreUnified
