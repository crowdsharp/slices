import W9LecamRatio2Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W9LecamRatio2Dag.FiniteAlphabetDivergenceSumAdapter

theorem alphabet_div_sum_ok : Specs.FiniteAlphabetDivergenceSumAdapterSpec := by
  intro n p q h
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

#print axioms alphabet_div_sum_ok
end W9LecamRatio2Dag.FiniteAlphabetDivergenceSumAdapter
