import W12BhatiaDavisMu8Dag.Specs
import W12BhatiaDavisMu8Dag.PointwiseBhatiaDavisChordWitness
import W12BhatiaDavisMu8Dag.WeightedBhatiaDavisLinearSumAdapter
import W12BhatiaDavisMu8Dag.MeanAndUnitMassSubstitutionAdapter
import W12BhatiaDavisMu8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (17 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (8 : ℝ) →
    (∑ i : Fin n, w i * (x i - (8 : ℝ)) ^ 2) ≤ (72 : ℝ)

theorem target_theorem : target_conjecture :=
  W12BhatiaDavisMu8Dag.ReductionGate.reduction_gate_ok
    W12BhatiaDavisMu8Dag.PointwiseBhatiaDavisChordWitness.bhatia_davis_chord_ok
    W12BhatiaDavisMu8Dag.WeightedBhatiaDavisLinearSumAdapter.weighted_bd_sum_ok
    W12BhatiaDavisMu8Dag.MeanAndUnitMassSubstitutionAdapter.mean_unit_mass_sub_ok

end SharpBounds
