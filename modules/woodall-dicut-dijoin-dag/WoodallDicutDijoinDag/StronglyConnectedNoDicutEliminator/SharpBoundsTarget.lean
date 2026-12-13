import WoodallDicutDijoinDag.Specs

open scoped Classical

namespace WoodallDicutDijoinDag.StronglyConnectedNoDicutEliminator


theorem strongly_conn_woodall_ok : WoodallDicutDijoinDag.Specs.StronglyConnectedNoDicutEliminatorSpec := by
  intro n m τ u v _ hnone
  refine ⟨fun _ => none, ?_⟩
  intro r U hnoIn hOut
  exact (hnone ⟨U, hnoIn, hOut⟩).elim

end WoodallDicutDijoinDag.StronglyConnectedNoDicutEliminator
