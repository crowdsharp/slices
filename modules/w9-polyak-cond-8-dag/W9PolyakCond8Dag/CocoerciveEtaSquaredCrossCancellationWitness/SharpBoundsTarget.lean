import W9PolyakCond8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9PolyakCond8Dag.CocoerciveEtaSquaredCrossCancellationWitness


theorem cocoercive_cross_cancel_ok : W9PolyakCond8Dag.Specs.CocoerciveEtaSquaredCrossCancellationWitnessSpec := by
  intro U V C h
  linarith only [h]

end W9PolyakCond8Dag.CocoerciveEtaSquaredCrossCancellationWitness
