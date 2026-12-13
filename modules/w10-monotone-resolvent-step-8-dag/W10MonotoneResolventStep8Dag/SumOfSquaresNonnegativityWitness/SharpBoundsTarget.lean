import W10MonotoneResolventStep8Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W10MonotoneResolventStep8Dag.SumOfSquaresNonnegativityWitness

theorem sos_nonneg_ok : Specs.SumOfSquaresNonnegativityWitnessSpec := by
  intro n a b
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

#print axioms sos_nonneg_ok
end W10MonotoneResolventStep8Dag.SumOfSquaresNonnegativityWitness
