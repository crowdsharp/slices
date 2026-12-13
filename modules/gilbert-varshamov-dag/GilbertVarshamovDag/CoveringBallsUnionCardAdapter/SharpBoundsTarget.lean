import GilbertVarshamovDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace GilbertVarshamovDag.CoveringBallsUnionCardAdapter


theorem covering_balls_union_ok : GilbertVarshamovDag.Specs.CoveringBallsUnionCardAdapterSpec := by
  classical
  intro q n V C B hcard hcover
  have hU : C.biUnion B = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion,Finset.mem_univ,iff_true]
    exact hcover y
  have h := Finset.card_biUnion_le_card_mul C B V hcard
  simpa [hU] using h

end GilbertVarshamovDag.CoveringBallsUnionCardAdapter
