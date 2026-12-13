import W11ChebyshevKrylovCond7Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11ChebyshevKrylovCond7Dag.AffineIntervalMapToUnitBallWitness

theorem affine_map_unit_ok : W11ChebyshevKrylovCond7Dag.Specs.AffineIntervalMapToUnitBallWitnessSpec := by
  intro x hlo hhi
  constructor
  · linarith only [hhi]
  · linarith only [hlo]

#print axioms affine_map_unit_ok

end W11ChebyshevKrylovCond7Dag.AffineIntervalMapToUnitBallWitness
