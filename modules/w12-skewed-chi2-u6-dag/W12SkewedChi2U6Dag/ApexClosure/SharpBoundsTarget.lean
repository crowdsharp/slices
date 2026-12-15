import W12SkewedChi2U6Dag.Specs
import W12SkewedChi2U6Dag.PointwiseSedrakyanReciprocalBoundWitness
import W12SkewedChi2U6Dag.PointwiseSkewedChi2TermDominanceAdapter
import W12SkewedChi2U6Dag.SkewedChi2FinsetSumAggregationAdapter
import W12SkewedChi2U6Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    (49 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤
      (36 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / q i) + (∑ i : Fin n, (p i - q i) ^ 2 / p i)

theorem target_theorem : target_conjecture :=
  W12SkewedChi2U6Dag.ReductionGate.reduction_gate_ok
    W12SkewedChi2U6Dag.PointwiseSedrakyanReciprocalBoundWitness.sedrakyan_recip_ok
    W12SkewedChi2U6Dag.PointwiseSkewedChi2TermDominanceAdapter.skewed_chi2_term_ok
    W12SkewedChi2U6Dag.SkewedChi2FinsetSumAggregationAdapter.skewed_chi2_sum_ok

end SharpBounds
