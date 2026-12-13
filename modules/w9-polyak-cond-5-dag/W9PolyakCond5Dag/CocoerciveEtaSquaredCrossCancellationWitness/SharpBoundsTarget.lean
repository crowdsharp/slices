import W9PolyakCond5Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9PolyakCond5Dag.CocoerciveEtaSquaredCrossCancellationWitness


theorem cocoercive_cross_cancel_ok : W9PolyakCond5Dag.Specs.CocoerciveEtaSquaredCrossCancellationWitnessSpec := by
  intro U V C h
  linarith only [h]

end W9PolyakCond5Dag.CocoerciveEtaSquaredCrossCancellationWitness
