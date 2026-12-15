import W12RockafellarProxK5Dag.Specs
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W12RockafellarProxK5Dag.PointwiseResolventSquareCompletionIdentityWitness


theorem resolvent_sq_comp_ok : W12RockafellarProxK5Dag.Specs.PointwiseResolventSquareCompletionIdentityWitnessSpec := by
  intro a b c e
  ring1

end W12RockafellarProxK5Dag.PointwiseResolventSquareCompletionIdentityWitness
