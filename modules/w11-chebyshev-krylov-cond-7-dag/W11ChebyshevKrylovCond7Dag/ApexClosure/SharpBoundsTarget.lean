/- CrowdSharp Constructive Sub-DAG Sink Module: `W11ChebyshevKrylovCond7Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11ChebyshevKrylovCond7Dag building blocks to close summit-w11-chebyshev-two-step-krylov-acceleration-cond-7
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11ChebyshevKrylovCond7Dag.Specs
import W11ChebyshevKrylovCond7Dag.AffineIntervalMapToUnitBallWitness
import W11ChebyshevKrylovCond7Dag.DegreeTwoChebyshevUnitIntervalBoundWitness
import W11ChebyshevKrylovCond7Dag.NormalizedKrylovPolynomialExpansionAdapter
import W11ChebyshevKrylovCond7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∃ c₁ c₂ : ℝ, ∀ x : ℝ,
    (1 : ℝ) ≤ x → x ≤ (7 : ℝ) →
    |1 + c₁ * x + c₂ * x ^ 2| ≤ ((9 : ℝ) / (23 : ℝ))

example : target_conjecture = W11ChebyshevKrylovCond7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11ChebyshevKrylovCond7Dag.ReductionGate.reduction_gate_ok
    W11ChebyshevKrylovCond7Dag.AffineIntervalMapToUnitBallWitness.affine_map_unit_ok
    W11ChebyshevKrylovCond7Dag.DegreeTwoChebyshevUnitIntervalBoundWitness.cheb_t2_bound_ok
    W11ChebyshevKrylovCond7Dag.NormalizedKrylovPolynomialExpansionAdapter.krylov_poly_id_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
