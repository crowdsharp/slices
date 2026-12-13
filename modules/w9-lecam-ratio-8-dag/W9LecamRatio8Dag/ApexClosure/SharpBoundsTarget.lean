import W9LecamRatio8Dag.Specs
import W9LecamRatio8Dag.BoundedLikelihoodAbsDiffVsSumWitness
import W9LecamRatio8Dag.PointwiseTriangularQuotientFromLinearWitness
import W9LecamRatio8Dag.FiniteAlphabetDivergenceSumAdapter
import W9LecamRatio8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ p i ≤ (8 : ℝ) * q i ∧ q i ≤ (8 : ℝ) * p i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤ ((7 : ℝ) / (9 : ℝ)) * (∑ i : Fin n, |p i - q i|)

example : target_conjecture = W9LecamRatio8Dag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  W9LecamRatio8Dag.ReductionGate.reduction_gate_ok
    W9LecamRatio8Dag.BoundedLikelihoodAbsDiffVsSumWitness.likelihood_abs_vs_sum_ok
    W9LecamRatio8Dag.PointwiseTriangularQuotientFromLinearWitness.tri_quotient_bound_ok
    W9LecamRatio8Dag.FiniteAlphabetDivergenceSumAdapter.alphabet_div_sum_ok

end SharpBounds
