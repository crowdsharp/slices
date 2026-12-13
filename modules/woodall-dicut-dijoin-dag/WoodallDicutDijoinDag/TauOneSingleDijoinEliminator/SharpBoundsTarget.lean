import WoodallDicutDijoinDag.Specs

open scoped Classical

namespace WoodallDicutDijoinDag.TauOneSingleDijoinEliminator


theorem tau1_woodall_dijoin_ok : WoodallDicutDijoinDag.Specs.TauOneSingleDijoinEliminatorSpec := by
  intro n m u v _
  refine ⟨fun _ => some 0, ?_⟩
  intro r U hnoIn hOut
  obtain ⟨e, he⟩ := hOut
  exact ⟨e, he.1, he.2, congrArg some (Subsingleton.elim _ _)⟩

end WoodallDicutDijoinDag.TauOneSingleDijoinEliminator
