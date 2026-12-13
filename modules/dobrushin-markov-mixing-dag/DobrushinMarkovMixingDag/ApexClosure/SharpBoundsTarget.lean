import DobrushinMarkovMixingDag.Specs
import DobrushinMarkovMixingDag.RankOneMinorizationCancellationAdapter
import DobrushinMarkovMixingDag.ResidualKernelRowSumWitness
import DobrushinMarkovMixingDag.NonnegativeMatrixL1ContractionWitness
import DobrushinMarkovMixingDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (π₀ μ ν : Fin n → ℝ) (ε : ℝ),
    1 ≤ n → 0 ≤ ε → ε ≤ 1 →
    (∀ i j : Fin n, 0 ≤ P i j ∧ ε * π₀ j ≤ P i j) →
    (∀ i : Fin n, ∑ j : Fin n, P i j = 1) →
    (∀ j : Fin n, 0 ≤ π₀ j) → (∑ j : Fin n, π₀ j = 1) →
    (∀ i : Fin n, 0 ≤ μ i ∧ 0 ≤ ν i) →
    (∑ i : Fin n, μ i = 1) → (∑ i : Fin n, ν i = 1) →
    ((1 / 2 : ℝ) * ∑ j : Fin n, |(∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j)|) ≤
      (1 - ε) * ((1 / 2 : ℝ) * ∑ i : Fin n, |μ i - ν i|)

example : target_conjecture = DobrushinMarkovMixingDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  DobrushinMarkovMixingDag.ReductionGate.reduction_gate_ok
    DobrushinMarkovMixingDag.RankOneMinorizationCancellationAdapter.rank_one_cancel_ok
    DobrushinMarkovMixingDag.ResidualKernelRowSumWitness.residual_row_sum_ok
    DobrushinMarkovMixingDag.NonnegativeMatrixL1ContractionWitness.nonneg_l1_contr_ok

end SharpBounds
