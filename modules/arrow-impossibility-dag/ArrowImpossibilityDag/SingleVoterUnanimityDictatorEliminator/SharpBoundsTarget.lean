import ArrowImpossibilityDag.Specs

open scoped Classical

namespace ArrowImpossibilityDag.SingleVoterUnanimityDictatorEliminator


theorem single_voter_dictator_ok : ArrowImpossibilityDag.Specs.SingleVoterUnanimityDictatorEliminatorSpec := by
  intro n m F hn _ unanimous
  subst n
  refine ⟨0, fun prof a b h => unanimous prof a b ?_⟩
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact h

end ArrowImpossibilityDag.SingleVoterUnanimityDictatorEliminator
