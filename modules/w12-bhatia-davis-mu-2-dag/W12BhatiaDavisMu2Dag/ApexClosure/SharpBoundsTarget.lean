/- CrowdSharp Constructive Sub-DAG Sink Module: `W12BhatiaDavisMu2Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W12BhatiaDavisMu2Dag building blocks to close summit-w12-bhatia-davis-variance-envelope-mu-2
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W12BhatiaDavisMu2Dag.Specs
import W12BhatiaDavisMu2Dag.PointwiseBhatiaDavisChordWitness
import W12BhatiaDavisMu2Dag.WeightedBhatiaDavisLinearSumAdapter
import W12BhatiaDavisMu2Dag.MeanAndUnitMassSubstitutionAdapter
import W12BhatiaDavisMu2Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (5 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (2 : ℝ) →
    (∑ i : Fin n, w i * (x i - (2 : ℝ)) ^ 2) ≤ (6 : ℝ)

example : target_conjecture = W12BhatiaDavisMu2Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W12BhatiaDavisMu2Dag.ReductionGate.reduction_gate_ok
    W12BhatiaDavisMu2Dag.PointwiseBhatiaDavisChordWitness.bhatia_davis_chord_ok
    W12BhatiaDavisMu2Dag.WeightedBhatiaDavisLinearSumAdapter.weighted_bd_sum_ok
    W12BhatiaDavisMu2Dag.MeanAndUnitMassSubstitutionAdapter.mean_unit_mass_sub_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
