import W11ChebyshevKrylovCond11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11ChebyshevKrylovCond11Dag.AffineIntervalMapToUnitBallWitness


theorem affine_map_unit_ok : W11ChebyshevKrylovCond11Dag.Specs.AffineIntervalMapToUnitBallWitnessSpec := by
  intro x hleft hright
  exact ⟨by linarith only [hright], by linarith only [hleft]⟩

end W11ChebyshevKrylovCond11Dag.AffineIntervalMapToUnitBallWitness
