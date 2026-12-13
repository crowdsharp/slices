import W9LecamRatio5Dag.Specs
import W9LecamRatio5Dag.BoundedLikelihoodAbsDiffVsSumWitness
import W9LecamRatio5Dag.PointwiseTriangularQuotientFromLinearWitness
import W9LecamRatio5Dag.FiniteAlphabetDivergenceSumAdapter
import W9LecamRatio5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (5 : ℝ) * q i ∧ q i ≤ (5 : ℝ) * p i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤ ((2 : ℝ) / (3 : ℝ)) * (∑ i : Fin n, |p i - q i|)

example : target_conjecture = W9LecamRatio5Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9LecamRatio5Dag.ReductionGate.reduction_gate_ok
    W9LecamRatio5Dag.BoundedLikelihoodAbsDiffVsSumWitness.likelihood_abs_vs_sum_ok
    W9LecamRatio5Dag.PointwiseTriangularQuotientFromLinearWitness.tri_quotient_bound_ok
    W9LecamRatio5Dag.FiniteAlphabetDivergenceSumAdapter.alphabet_div_sum_ok

end SharpBounds
