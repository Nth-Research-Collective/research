import SenderLocal

/-! Stock accounting for the lossless counter pair. At a frame boundary
the sender has `b` low jobs and the receiver has `h` high jobs. A later
frame releases one low job and consumes two high jobs. The transport
proof must account for every delivery, with no job in transit at a cut. -/

namespace QueueLocal

open Challenge

/-- At the end of frame zero, the remaining stock is `m-1`. If another
frame follows, at least one high job must already wait at the boundary. -/
theorem first_frame_stock (n p m early delivered : ℕ)
    (hm : m + p = n + 2) (hmpos : 1 ≤ m)
    (hearly : min (n + 1) (p + 1) ≤ early)
    (hcount : early ≤ delivered ∧ delivered ≤ n + 1) :
    p ≤ early ∧
    (n + 1 - delivered) + (delivered - p) = m - 1 ∧
    (1 < m → 1 ≤ delivered - p) ∧
    (m = 1 → delivered = n + 1) := by
  simp only [min_le_iff] at hearly
  omega

/-- The first slot consumes an old high job. Two early deliveries (or all
available low stock, if less) suffice for the final slot and the next cut. -/
theorem later_frame_stock (r b h early delivered : ℕ)
    (hstock : b + h = r) (hwait : 1 ≤ h)
    (hearly : min (b + 1) 2 ≤ early)
    (hcount : early ≤ delivered ∧ delivered ≤ b + 1) :
    2 ≤ h + early ∧
    (b + 1 - delivered) + (h + delivered - 2) = r - 1 ∧
    (1 < r → 1 ≤ h + delivered - 2) ∧
    (r = 1 → b = 0 ∧ h = 1 ∧ delivered = 1) := by
  simp only [min_le_iff] at hearly
  omega

/-- Smallest later nonterminal stock with both sides nonempty. At the
second high slot all initial high stock has been used. One low job waits. -/
private def receiver : Network := (1, [(0, 1), (0, 2)], [])

example (o : EventOrder) :
    tickLocal receiver 0 o ([[1], [0]], [⟨0, [0], 1⟩]) [] =
      ([[1]], [⟨0, [0], 1⟩]) := by
  exact tick_queued_high receiver 0 0 1 [] [] o 1 rfl rfl (by decide)

-- The same high job arrives one tick later. The old low job starts first
-- under the old-waiters rule. The arrival-first rule still starts high.
example :
    tickLocal receiver 0 .oldWaitersFirst ([[1]], [⟨0, [0], 1⟩]) [[0]] =
      ([[0]], [⟨0, [1], 2⟩]) := by
  exact tick_release_at_low_completion receiver 0 0 1 [] [] .oldWaitersFirst 1
    rfl rfl (by decide)

example :
    tickLocal receiver 0 .arrivalsFirst ([[1]], [⟨0, [0], 1⟩]) [[0]] =
      ([[1]], [⟨0, [0], 1⟩]) := by
  exact tick_release_at_low_completion receiver 0 0 1 [] [] .arrivalsFirst 1
    rfl rfl (by decide)

#print axioms first_frame_stock
#print axioms later_frame_stock

end QueueLocal
