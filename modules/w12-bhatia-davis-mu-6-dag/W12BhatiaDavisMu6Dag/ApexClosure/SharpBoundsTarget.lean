/- CrowdSharp Constructive Sub-DAG Sink Module: `W12BhatiaDavisMu6Dag.ApexClosure`
   Role: Top-level .olean assembly sink importing W12BhatiaDavisMu6Dag building blocks to close summit-w12-bhatia-davis-variance-envelope-mu-6
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import W12BhatiaDavisMu6Dag.Specs
import W12BhatiaDavisMu6Dag.PointwiseBhatiaDavisChordWitness
import W12BhatiaDavisMu6Dag.WeightedBhatiaDavisLinearSumAdapter
import W12BhatiaDavisMu6Dag.MeanAndUnitMassSubstitutionAdapter
import W12BhatiaDavisMu6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (13 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (6 : ℝ) →
    (∑ i : Fin n, w i * (x i - (6 : ℝ)) ^ 2) ≤ (42 : ℝ)

example : target_conjecture = W12BhatiaDavisMu6Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W12BhatiaDavisMu6Dag.ReductionGate.reduction_gate_ok
    W12BhatiaDavisMu6Dag.PointwiseBhatiaDavisChordWitness.bhatia_davis_chord_ok
    W12BhatiaDavisMu6Dag.WeightedBhatiaDavisLinearSumAdapter.weighted_bd_sum_ok
    W12BhatiaDavisMu6Dag.MeanAndUnitMassSubstitutionAdapter.mean_unit_mass_sub_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
