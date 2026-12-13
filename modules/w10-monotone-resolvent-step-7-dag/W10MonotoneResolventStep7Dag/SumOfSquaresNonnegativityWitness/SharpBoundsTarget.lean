import W10MonotoneResolventStep7Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W10MonotoneResolventStep7Dag.SumOfSquaresNonnegativityWitness


theorem sos_nonneg_ok : W10MonotoneResolventStep7Dag.Specs.SumOfSquaresNonnegativityWitnessSpec := by
  intro d a b
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

end W10MonotoneResolventStep7Dag.SumOfSquaresNonnegativityWitness
