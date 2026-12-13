import LovaszSaksLogrankDag.Specs

namespace LovaszSaksLogrankDag.EmptyMatrixOneRectEliminator

open Specs

theorem empty_matrix_logrank_ok : EmptyMatrixOneRectEliminatorSpec := by
  intro m n M h
  refine ⟨fun _ _ => 0, fun _ _ => False, fun _ _ => False, fun _ => 0, ?_, ?_⟩
  · rcases h with rfl | rfl
    · exact fun i => i.elim0
    · exact fun _ j => j.elim0
  · exact fun _ _ _ hR => hR.elim

#print axioms empty_matrix_logrank_ok

end LovaszSaksLogrankDag.EmptyMatrixOneRectEliminator
