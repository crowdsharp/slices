import W11ChebyshevKrylovCond10Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11ChebyshevKrylovCond10Dag.DegreeTwoChebyshevUnitIntervalBoundWitness

theorem cheb_t2_bound_ok : W11ChebyshevKrylovCond10Dag.Specs.DegreeTwoChebyshevUnitIntervalBoundWitnessSpec := by
  intro z hlo hhi
  have hprod : 0 ≤ (z + 1) * (1 - z) :=
    mul_nonneg (by linarith only [hlo]) (sub_nonneg.mpr hhi)
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg z]
  · nlinarith only [hprod]

#print axioms cheb_t2_bound_ok

end W11ChebyshevKrylovCond10Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
