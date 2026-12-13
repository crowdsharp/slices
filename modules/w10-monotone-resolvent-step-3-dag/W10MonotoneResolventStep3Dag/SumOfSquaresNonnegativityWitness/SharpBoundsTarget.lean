import W10MonotoneResolventStep3Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W10MonotoneResolventStep3Dag.SumOfSquaresNonnegativityWitness


theorem sos_nonneg_ok : W10MonotoneResolventStep3Dag.Specs.SumOfSquaresNonnegativityWitnessSpec := by
  intro d a b
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

end W10MonotoneResolventStep3Dag.SumOfSquaresNonnegativityWitness
