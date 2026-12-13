import W11ChebyshevKrylovCond11Dag.Specs
import W11ChebyshevKrylovCond11Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond11Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond11Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (11 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((25 : ℝ) / (47 : ℝ))

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond11Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond11Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond11Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond11Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds
