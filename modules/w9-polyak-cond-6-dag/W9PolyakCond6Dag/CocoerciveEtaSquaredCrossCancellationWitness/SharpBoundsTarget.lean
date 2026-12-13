import W9PolyakCond6Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9PolyakCond6Dag.CocoerciveEtaSquaredCrossCancellationWitness


theorem cocoercive_cross_cancel_ok : W9PolyakCond6Dag.Specs.CocoerciveEtaSquaredCrossCancellationWitnessSpec := by
  intro U V C h
  linarith only [h]

end W9PolyakCond6Dag.CocoerciveEtaSquaredCrossCancellationWitness
