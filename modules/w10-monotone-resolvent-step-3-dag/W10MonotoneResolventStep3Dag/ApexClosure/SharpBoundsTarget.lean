/- CrowdSharp Constructive Sub-DAG Sink Module: `W10MonotoneResolventStep3Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W10MonotoneResolventStep3Dag building blocks to close summit-w10-monotone-resolvent-contraction-step-3
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W10MonotoneResolventStep3Dag.Specs
import W10MonotoneResolventStep3Dag.ResolventResidualExactSosIdentityAdapter
import W10MonotoneResolventStep3Dag.SumOfSquaresNonnegativityWitness
import W10MonotoneResolventStep3Dag.InverseSquareScalingDivisionAdapter
import W10MonotoneResolventStep3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (a b : Fin d → ℝ),
    (3 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ ((1 : ℝ) / (16 : ℝ)) * (∑ i : Fin d, (a i + b i) ^ 2)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `W10MonotoneResolventStep3Dag.*` modules:
theorem target_theorem : target_conjecture :=
  W10MonotoneResolventStep3Dag.ReductionGate.reduction_gate_ok
    W10MonotoneResolventStep3Dag.ResolventResidualExactSosIdentityAdapter.resolvent_sos_id_ok
    W10MonotoneResolventStep3Dag.SumOfSquaresNonnegativityWitness.sos_nonneg_ok
    W10MonotoneResolventStep3Dag.InverseSquareScalingDivisionAdapter.inv_sq_div_ok

#print axioms target_theorem

end SharpBounds
