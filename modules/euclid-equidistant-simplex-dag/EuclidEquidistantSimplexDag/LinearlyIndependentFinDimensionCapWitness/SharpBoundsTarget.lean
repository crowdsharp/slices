import EuclidEquidistantSimplexDag.Specs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

namespace EuclidEquidistantSimplexDag.LinearlyIndependentFinDimensionCapWitness

theorem lin_indep_fin_cap_ok : Specs.LinearlyIndependentFinDimensionCapWitnessSpec := by
  intro d r u h
  have hi : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    exact h c (fun k => by simpa using congrFun hc k)
  simpa [Module.finrank_fin_fun] using hi.fintype_card_le_finrank

end EuclidEquidistantSimplexDag.LinearlyIndependentFinDimensionCapWitness

#print axioms EuclidEquidistantSimplexDag.LinearlyIndependentFinDimensionCapWitness.lin_indep_fin_cap_ok
