import W10FriedrichsRobinN3Dag.Specs
import Mathlib.Tactic.Abel

namespace W10FriedrichsRobinN3Dag.BoundaryDifferenceTelescopingIdentityWitness

theorem boundary_tele_id_ok : Specs.BoundaryDifferenceTelescopingIdentityWitnessSpec := by
  intro u
  rw [Finset.sum_range_sub]
  abel

#print axioms boundary_tele_id_ok
end W10FriedrichsRobinN3Dag.BoundaryDifferenceTelescopingIdentityWitness
