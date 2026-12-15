import W11ChebyshevKrylovCond9Dag.Specs
import W11ChebyshevKrylovCond9Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond9Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond9Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond9Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (9 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((8 : ℝ) / (17 : ℝ))

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond9Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond9Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond9Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond9Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds
