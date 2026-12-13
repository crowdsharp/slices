/- CrowdSharp Constructive Sub-DAG Sink Module: `W11RennieCauchy1x7Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W11RennieCauchy1x7Dag building blocks to close summit-w11-rennie-additive-reverse-cauchy-1-7
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W11RennieCauchy1x7Dag.Specs
import W11RennieCauchy1x7Dag.PointwiseRennieSecantUpperWitness
import W11RennieCauchy1x7Dag.WeightedRennieLinearSumAdapter
import W11RennieCauchy1x7Dag.UnitWeightCeilingNormalizationAdapter
import W11RennieCauchy1x7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (7 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (7 : ℝ) * (∑ i : Fin n, w i / x i) ≤ (8 : ℝ)

example : target_conjecture = W11RennieCauchy1x7Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W11RennieCauchy1x7Dag.ReductionGate.reduction_gate_ok
    W11RennieCauchy1x7Dag.PointwiseRennieSecantUpperWitness.rennie_secant_ok
    W11RennieCauchy1x7Dag.WeightedRennieLinearSumAdapter.weighted_rennie_sum_ok
    W11RennieCauchy1x7Dag.UnitWeightCeilingNormalizationAdapter.unit_weight_norm_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
