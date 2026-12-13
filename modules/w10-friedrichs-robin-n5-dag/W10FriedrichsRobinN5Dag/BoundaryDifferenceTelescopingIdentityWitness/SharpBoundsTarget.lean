import W10FriedrichsRobinN5Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN5Dag.BoundaryDifferenceTelescopingIdentityWitness


theorem boundary_tele_id_ok : W10FriedrichsRobinN5Dag.Specs.BoundaryDifferenceTelescopingIdentityWitnessSpec := by
  intro u
  exact Finset.eq_sum_range_sub u 5

end W10FriedrichsRobinN5Dag.BoundaryDifferenceTelescopingIdentityWitness
