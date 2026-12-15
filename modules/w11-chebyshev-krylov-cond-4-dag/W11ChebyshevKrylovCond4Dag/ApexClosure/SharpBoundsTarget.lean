import W11ChebyshevKrylovCond4Dag.Specs
import W11ChebyshevKrylovCond4Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond4Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond4Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (4 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((9 : ℝ) / (41 : ℝ))

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond4Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond4Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond4Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond4Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds
