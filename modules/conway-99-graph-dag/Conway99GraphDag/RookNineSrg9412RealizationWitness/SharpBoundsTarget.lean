import Conway99GraphDag.Specs

open scoped Classical

namespace Conway99GraphDag.RookNineSrg9412RealizationWitness


theorem rook_nine_srg_9412_ok : Conway99GraphDag.Specs.RookNineSrg9412RealizationWitnessSpec := by
  let rook (u v : Fin 9) : Bool :=
    decide (u ≠ v ∧ (u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3))
  refine ⟨rook, ?_⟩
  unfold Conway99GraphDag.Specs.IsSrg
  decide

end Conway99GraphDag.RookNineSrg9412RealizationWitness
