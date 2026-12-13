import W9RiccatiLqrP8Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W9RiccatiLqrP8Dag.HorizonValueFunctionTelescopingIdentityWitness


theorem horizon_value_tele_ok : W9RiccatiLqrP8Dag.Specs.HorizonValueFunctionTelescopingIdentityWitnessSpec := by
  intro T x
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end W9RiccatiLqrP8Dag.HorizonValueFunctionTelescopingIdentityWitness
