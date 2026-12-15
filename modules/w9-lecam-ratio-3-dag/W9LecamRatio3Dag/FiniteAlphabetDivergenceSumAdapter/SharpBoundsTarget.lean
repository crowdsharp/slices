import W9LecamRatio3Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W9LecamRatio3Dag.FiniteAlphabetDivergenceSumAdapter


theorem alphabet_div_sum_ok : W9LecamRatio3Dag.Specs.FiniteAlphabetDivergenceSumAdapterSpec := by
  intro n p q h
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

end W9LecamRatio3Dag.FiniteAlphabetDivergenceSumAdapter
