import SchwartzZippelPitDag.Specs
import Mathlib.Algebra.Polynomial.Roots

open scoped Classical

namespace SchwartzZippelPitDag.UnivariateRealFinsetRootCapWitness


theorem univariate_root_cap_ok : SchwartzZippelPitDag.Specs.UnivariateRealFinsetRootCapWitnessSpec := by
  classical
  intro Q S hQ
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hQ).mpr ((Finset.mem_filter.mp (Finset.mem_val.mp hx)).2)

end SchwartzZippelPitDag.UnivariateRealFinsetRootCapWitness
