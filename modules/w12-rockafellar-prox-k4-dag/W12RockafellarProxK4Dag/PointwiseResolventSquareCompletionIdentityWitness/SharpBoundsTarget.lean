import W12RockafellarProxK4Dag.Specs
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W12RockafellarProxK4Dag.PointwiseResolventSquareCompletionIdentityWitness


theorem resolvent_sq_comp_ok : W12RockafellarProxK4Dag.Specs.PointwiseResolventSquareCompletionIdentityWitnessSpec := by
  intro a b c e
  ring1

end W12RockafellarProxK4Dag.PointwiseResolventSquareCompletionIdentityWitness
