import W11ChebyshevKrylovCond4Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11ChebyshevKrylovCond4Dag.AffineIntervalMapToUnitBallWitness

theorem affine_map_unit_ok : W11ChebyshevKrylovCond4Dag.Specs.AffineIntervalMapToUnitBallWitnessSpec := by
  intro x hlo hhi
  constructor
  · linarith only [hhi]
  · linarith only [hlo]

#print axioms affine_map_unit_ok

end W11ChebyshevKrylovCond4Dag.AffineIntervalMapToUnitBallWitness
