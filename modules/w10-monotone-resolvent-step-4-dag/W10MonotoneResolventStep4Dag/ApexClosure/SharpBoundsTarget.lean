/- CrowdSharp Constructive Sub-DAG Sink Module: `W10MonotoneResolventStep4Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10MonotoneResolventStep4Dag building blocks to close summit-w10-monotone-resolvent-contraction-step-4
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10MonotoneResolventStep4Dag.Specs
import W10MonotoneResolventStep4Dag.ResolventResidualExactSosIdentityAdapter
import W10MonotoneResolventStep4Dag.SumOfSquaresNonnegativityWitness
import W10MonotoneResolventStep4Dag.InverseSquareScalingDivisionAdapter
import W10MonotoneResolventStep4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    (4 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ ((1 : ℝ) / (25 : ℝ)) * (∑ i : Fin d, (a i + b i) ^ 2)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10MonotoneResolventStep4Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10MonotoneResolventStep4Dag.ReductionGate.reduction_gate_ok
    W10MonotoneResolventStep4Dag.ResolventResidualExactSosIdentityAdapter.resolvent_sos_id_ok
    W10MonotoneResolventStep4Dag.SumOfSquaresNonnegativityWitness.sos_nonneg_ok
    W10MonotoneResolventStep4Dag.InverseSquareScalingDivisionAdapter.inv_sq_div_ok

#print axioms target_theorem

end SharpBounds
