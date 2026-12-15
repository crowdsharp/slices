import W9PolyakCond11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9PolyakCond11Dag.CocoerciveEtaSquaredCrossCancellationWitness


theorem cocoercive_cross_cancel_ok : W9PolyakCond11Dag.Specs.CocoerciveEtaSquaredCrossCancellationWitnessSpec := by
  intro U V C h
  linarith only [h]

end W9PolyakCond11Dag.CocoerciveEtaSquaredCrossCancellationWitness
