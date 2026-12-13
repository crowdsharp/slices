import W9RiccatiLqrP11Dag.Specs
import Mathlib.Tactic.Abel

namespace W9RiccatiLqrP11Dag.HorizonValueFunctionTelescopingIdentityWitness

theorem horizon_value_tele_ok : Specs.HorizonValueFunctionTelescopingIdentityWitnessSpec := by
  intro T x
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    abel

#print axioms horizon_value_tele_ok
end W9RiccatiLqrP11Dag.HorizonValueFunctionTelescopingIdentityWitness
