import W9PolyakCond3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9PolyakCond3Dag.CocoerciveEtaSquaredCrossCancellationWitness


theorem cocoercive_cross_cancel_ok : W9PolyakCond3Dag.Specs.CocoerciveEtaSquaredCrossCancellationWitnessSpec := by
  intro U V C h
  linarith only [h]

end W9PolyakCond3Dag.CocoerciveEtaSquaredCrossCancellationWitness
