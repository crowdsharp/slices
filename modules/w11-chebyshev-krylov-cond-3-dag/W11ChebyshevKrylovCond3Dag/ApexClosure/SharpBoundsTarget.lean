/- CrowdSharp Constructive Sub-DAG Sink Module: `W11ChebyshevKrylovCond3Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11ChebyshevKrylovCond3Dag building blocks to close summit-w11-chebyshev-two-step-krylov-acceleration-cond-3
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11ChebyshevKrylovCond3Dag.Specs
import W11ChebyshevKrylovCond3Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond3Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond3Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (3 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((1 : ℝ) / (7 : ℝ))

example : target_conjecture = W11ChebyshevKrylovCond3Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond3Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond3Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond3Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond3Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
