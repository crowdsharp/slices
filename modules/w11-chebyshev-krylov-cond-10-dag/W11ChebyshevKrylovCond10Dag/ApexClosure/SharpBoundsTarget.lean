/- CrowdSharp Constructive Sub-DAG Sink Module: `W11ChebyshevKrylovCond10Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11ChebyshevKrylovCond10Dag building blocks to close summit-w11-chebyshev-two-step-krylov-acceleration-cond-10
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11ChebyshevKrylovCond10Dag.Specs
import W11ChebyshevKrylovCond10Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond10Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond10Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (10 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((81 : ℝ) / (161 : ℝ))

example : target_conjecture = W11ChebyshevKrylovCond10Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond10Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond10Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond10Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond10Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
