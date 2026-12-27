import FanMap
import Circles

/-!
# Theorem 4.1
-/

universe u

namespace PropA

theorem theorem_4_1 : Theorem_4_1.{u} := fun V Θ hΘ F hb =>
  ⟨fun hs h => RelatorFamily.cancellation_c6 hΘ hb hs h,
    fun hs h h4 => RelatorFamily.cancellation_c4t4 hΘ hb hs h ((lemma_4_2 V Θ F).1 h4),
    fun C hs h h4 => C.cancellation hΘ hb hs h ((lemma_4_2 V Θ F).2 C h4)⟩

end PropA
