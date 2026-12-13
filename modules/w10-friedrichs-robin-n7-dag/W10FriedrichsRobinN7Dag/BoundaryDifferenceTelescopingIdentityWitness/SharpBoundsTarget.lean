import W10FriedrichsRobinN7Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN7Dag.BoundaryDifferenceTelescopingIdentityWitness


theorem boundary_tele_id_ok : W10FriedrichsRobinN7Dag.Specs.BoundaryDifferenceTelescopingIdentityWitnessSpec := by
  intro u
  exact Finset.eq_sum_range_sub u 7

end W10FriedrichsRobinN7Dag.BoundaryDifferenceTelescopingIdentityWitness
