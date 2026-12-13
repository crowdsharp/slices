import W9RiccatiLqrP6Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W9RiccatiLqrP6Dag.HorizonValueFunctionTelescopingIdentityWitness


theorem horizon_value_tele_ok : W9RiccatiLqrP6Dag.Specs.HorizonValueFunctionTelescopingIdentityWitnessSpec := by
  intro T x
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end W9RiccatiLqrP6Dag.HorizonValueFunctionTelescopingIdentityWitness
