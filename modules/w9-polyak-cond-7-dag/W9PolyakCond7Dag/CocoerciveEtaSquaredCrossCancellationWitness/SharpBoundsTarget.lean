import W9PolyakCond7Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9PolyakCond7Dag.CocoerciveEtaSquaredCrossCancellationWitness

theorem cocoercive_cross_cancel_ok : Specs.CocoerciveEtaSquaredCrossCancellationWitnessSpec := by
  intro U V C h
  linarith only [h]

#print axioms cocoercive_cross_cancel_ok
end W9PolyakCond7Dag.CocoerciveEtaSquaredCrossCancellationWitness
