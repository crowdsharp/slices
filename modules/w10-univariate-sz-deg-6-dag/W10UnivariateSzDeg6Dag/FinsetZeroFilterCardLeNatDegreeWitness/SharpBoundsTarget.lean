import W10UnivariateSzDeg6Dag.Specs
import Mathlib.Algebra.Polynomial.Roots

open scoped Classical

namespace W10UnivariateSzDeg6Dag.FinsetZeroFilterCardLeNatDegreeWitness


theorem zero_card_le_natdeg_ok : W10UnivariateSzDeg6Dag.Specs.FinsetZeroFilterCardLeNatDegreeWitnessSpec := by
  classical
  intro P S hP
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hP).mpr ((Finset.mem_filter.mp (Finset.mem_val.mp hx)).2)

#print axioms zero_card_le_natdeg_ok

end W10UnivariateSzDeg6Dag.FinsetZeroFilterCardLeNatDegreeWitness
