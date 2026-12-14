import DanzerConvexPiercingDag.Specs
import Mathlib.Algebra.Order.Floor.Ring

open scoped Classical

namespace DanzerConvexPiercingDag.FatAxisRectangleIntegerLatticePiercingEliminator


theorem fat_rect_z2_pierce_ok : DanzerConvexPiercingDag.Specs.FatAxisRectangleIntegerLatticePiercingEliminatorSpec := by

  intro a b c d hab hcd
  refine ⟨((⌈a⌉ : ℤ), (⌈c⌉ : ℤ)), ⟨⌈a⌉, ⌈c⌉, rfl, rfl⟩, ?_⟩
  exact ⟨Int.le_ceil a, (Int.ceil_lt_add_one a).le.trans hab,
    Int.le_ceil c, (Int.ceil_lt_add_one c).le.trans hcd⟩


end DanzerConvexPiercingDag.FatAxisRectangleIntegerLatticePiercingEliminator
