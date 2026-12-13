import W11ChebyshevKrylovCond8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11ChebyshevKrylovCond8Dag.AffineIntervalMapToUnitBallWitness


theorem affine_map_unit_ok : W11ChebyshevKrylovCond8Dag.Specs.AffineIntervalMapToUnitBallWitnessSpec := by
  intro x hleft hright
  exact ⟨by linarith only [hright], by linarith only [hleft]⟩

end W11ChebyshevKrylovCond8Dag.AffineIntervalMapToUnitBallWitness
