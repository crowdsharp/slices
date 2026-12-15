import W11ChebyshevKrylovCond8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11ChebyshevKrylovCond8Dag.DegreeTwoChebyshevUnitIntervalBoundWitness


theorem cheb_t2_bound_ok : W11ChebyshevKrylovCond8Dag.Specs.DegreeTwoChebyshevUnitIntervalBoundWitnessSpec := by
  intro z hlo hhi
  apply abs_le.mpr
  have ha : 0 ≤ 1 - z := sub_nonneg.mpr hhi
  have hb : 0 ≤ 1 + z := by linarith only [hlo]
  exact ⟨by nlinarith only [sq_nonneg z], by nlinarith only [mul_nonneg ha hb]⟩

end W11ChebyshevKrylovCond8Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
