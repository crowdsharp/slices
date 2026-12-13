import W10FriedrichsRobinN4Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN4Dag.BoundaryDifferenceTelescopingIdentityWitness


theorem boundary_tele_id_ok : W10FriedrichsRobinN4Dag.Specs.BoundaryDifferenceTelescopingIdentityWitnessSpec := by
  intro u
  exact Finset.eq_sum_range_sub u 4

end W10FriedrichsRobinN4Dag.BoundaryDifferenceTelescopingIdentityWitness
