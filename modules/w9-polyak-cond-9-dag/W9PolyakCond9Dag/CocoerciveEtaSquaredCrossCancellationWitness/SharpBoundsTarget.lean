import W9PolyakCond9Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9PolyakCond9Dag.CocoerciveEtaSquaredCrossCancellationWitness

theorem cocoercive_cross_cancel_ok : Specs.CocoerciveEtaSquaredCrossCancellationWitnessSpec := by
  intro U V C h
  linarith only [h]

#print axioms cocoercive_cross_cancel_ok
end W9PolyakCond9Dag.CocoerciveEtaSquaredCrossCancellationWitness
