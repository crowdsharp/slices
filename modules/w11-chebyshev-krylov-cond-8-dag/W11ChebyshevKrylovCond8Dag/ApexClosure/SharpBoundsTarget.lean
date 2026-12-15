import W11ChebyshevKrylovCond8Dag.Specs
import W11ChebyshevKrylovCond8Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond8Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond8Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (8 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((49 : ℝ) / (113 : ℝ))

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond8Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond8Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond8Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond8Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds
