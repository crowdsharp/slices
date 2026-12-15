import WegnerPlanarSquareDag.Specs

open scoped Classical

namespace WegnerPlanarSquareDag.SmallOrderLeWegnerBoundEliminator


theorem n_le_wegner_bound_ok : WegnerPlanarSquareDag.Specs.SmallOrderLeWegnerBoundEliminatorSpec := by
  intro n d G _ hsize
  refine ⟨fun u => ⟨u.val, u.isLt.trans_le hsize⟩, ?_⟩
  intro u v hne _
  exact fun h => hne (Fin.ext (congrArg (fun a : Fin (Specs.wegnerBound d) => a.val) h))

end WegnerPlanarSquareDag.SmallOrderLeWegnerBoundEliminator
