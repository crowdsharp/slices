import CountMinSketchDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CountMinSketchDag.PointwiseNoUnderestimationWitness


theorem pointwise_no_underest_ok : CountMinSketchDag.Specs.PointwiseNoUnderestimationWitnessSpec := by
  intro U S B H f i hf s
  exact Finset.single_le_sum (fun j _ => hf j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

end CountMinSketchDag.PointwiseNoUnderestimationWitness
