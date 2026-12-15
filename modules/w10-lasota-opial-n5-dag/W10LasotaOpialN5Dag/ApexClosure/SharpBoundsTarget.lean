/- CrowdSharp Constructive Sub-DAG Sink Module: `W10LasotaOpialN5Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10LasotaOpialN5Dag building blocks to close summit-w10-lasota-opial-discrete-difference-n5
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10LasotaOpialN5Dag.Specs
import W10LasotaOpialN5Dag.ClampedPrefixTriangleStepBoundWitness
import W10LasotaOpialN5Dag.TriangularDoubleSumSquareIdentityWitness
import W10LasotaOpialN5Dag.FiniteDifferenceCauchySchwarzCeilingWitness
import W10LasotaOpialN5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ x : ℕ → ℝ,
    x 0 = 0 →
    (∑ j ∈ Finset.range 5, |x j + x (j + 1)| * |x (j + 1) - x j|) ≤ (5 : ℝ) * (∑ j ∈ Finset.range 5, (x (j + 1) - x j) ^ 2)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10LasotaOpialN5Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10LasotaOpialN5Dag.ReductionGate.reduction_gate_ok
    W10LasotaOpialN5Dag.ClampedPrefixTriangleStepBoundWitness.prefix_tri_step_ok
    W10LasotaOpialN5Dag.TriangularDoubleSumSquareIdentityWitness.tri_double_sum_sq_ok
    W10LasotaOpialN5Dag.FiniteDifferenceCauchySchwarzCeilingWitness.diff_cs_ceil_ok

#print axioms target_theorem

end SharpBounds
