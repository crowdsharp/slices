import W11ChebyshevKrylovCond5Dag.Specs
import W11ChebyshevKrylovCond5Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond5Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond5Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (5 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((2 : ℝ) / (7 : ℝ))

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond5Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond5Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond5Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond5Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds
