import W10MonotoneResolventStep2Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W10MonotoneResolventStep2Dag.SumOfSquaresNonnegativityWitness

theorem sos_nonneg_ok : Specs.SumOfSquaresNonnegativityWitnessSpec := by
  intro n a b
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

#print axioms sos_nonneg_ok
end W10MonotoneResolventStep2Dag.SumOfSquaresNonnegativityWitness
