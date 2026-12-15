import CycleDoubleCoverDag.Specs

open scoped Classical

namespace CycleDoubleCoverDag.EulerianTwoCopyCoverEliminator


theorem eulerian_two_copy_cdc_ok : CycleDoubleCoverDag.Specs.EulerianTwoCopyCoverEliminatorSpec := by
  intro n m u v hEuler
  refine ⟨2, fun _ _ => true, fun _ => hEuler, ?_⟩
  intro e
  simp

end CycleDoubleCoverDag.EulerianTwoCopyCoverEliminator
