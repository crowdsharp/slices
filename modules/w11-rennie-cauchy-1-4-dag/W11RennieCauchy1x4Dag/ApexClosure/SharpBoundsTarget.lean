/- CrowdSharp Constructive Sub-DAG Sink Module: `W11RennieCauchy1x4Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11RennieCauchy1x4Dag building blocks to close summit-w11-rennie-additive-reverse-cauchy-1-4
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11RennieCauchy1x4Dag.Specs
import W11RennieCauchy1x4Dag.PointwiseRennieSecantUpperWitness
import W11RennieCauchy1x4Dag.WeightedRennieLinearSumAdapter
import W11RennieCauchy1x4Dag.UnitWeightCeilingNormalizationAdapter
import W11RennieCauchy1x4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (4 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (4 : ℝ) * (∑ i : Fin n, w i / x i) ≤ (5 : ℝ)

example : target_conjecture = W11RennieCauchy1x4Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11RennieCauchy1x4Dag.ReductionGate.reduction_gate_ok
    W11RennieCauchy1x4Dag.PointwiseRennieSecantUpperWitness.rennie_secant_ok
    W11RennieCauchy1x4Dag.WeightedRennieLinearSumAdapter.weighted_rennie_sum_ok
    W11RennieCauchy1x4Dag.UnitWeightCeilingNormalizationAdapter.unit_weight_norm_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
