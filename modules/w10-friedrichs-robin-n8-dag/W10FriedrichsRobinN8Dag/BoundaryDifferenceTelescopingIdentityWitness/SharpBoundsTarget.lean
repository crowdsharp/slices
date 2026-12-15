import W10FriedrichsRobinN8Dag.Specs
import Mathlib.Tactic.Abel

namespace W10FriedrichsRobinN8Dag.BoundaryDifferenceTelescopingIdentityWitness

theorem boundary_tele_id_ok : Specs.BoundaryDifferenceTelescopingIdentityWitnessSpec := by
  intro u
  rw [Finset.sum_range_sub]
  abel

#print axioms boundary_tele_id_ok
end W10FriedrichsRobinN8Dag.BoundaryDifferenceTelescopingIdentityWitness
