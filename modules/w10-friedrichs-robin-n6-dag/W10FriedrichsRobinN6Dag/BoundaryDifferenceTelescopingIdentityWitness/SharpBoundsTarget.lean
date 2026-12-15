import W10FriedrichsRobinN6Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN6Dag.BoundaryDifferenceTelescopingIdentityWitness


theorem boundary_tele_id_ok : W10FriedrichsRobinN6Dag.Specs.BoundaryDifferenceTelescopingIdentityWitnessSpec := by
  intro u
  exact Finset.eq_sum_range_sub u 6

end W10FriedrichsRobinN6Dag.BoundaryDifferenceTelescopingIdentityWitness
