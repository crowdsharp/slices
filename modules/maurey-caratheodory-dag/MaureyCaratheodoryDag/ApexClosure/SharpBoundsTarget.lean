import MaureyCaratheodoryDag.Specs
import MaureyCaratheodoryDag.SingleDrawCenteredVarianceWitness
import MaureyCaratheodoryDag.ProductEmpiricalMeanVarianceWitness
import MaureyCaratheodoryDag.ProbabilisticTupleMinimumAdapter
import MaureyCaratheodoryDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (m d k : ℕ) (R : ℝ) (v : Fin m → (Fin d → ℝ)) (w : Fin m → ℝ),
    1 ≤ m → 1 ≤ d → 1 ≤ k → 0 ≤ R →
    (∀ j : Fin m, (∑ c : Fin d, (v j c) ^ 2) ≤ R ^ 2) →
    (∀ j : Fin m, 0 ≤ w j) →
    (∑ j : Fin m, w j = 1) →
    ∃ idx : Fin k → Fin m,
      (∑ c : Fin d, (((1 : ℝ) / (k : ℝ)) * (∑ t : Fin k, v (idx t) c) - (∑ j : Fin m, w j * v j c)) ^ 2) ≤
        (R ^ 2) / (k : ℝ)

example : target_conjecture = MaureyCaratheodoryDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  MaureyCaratheodoryDag.ReductionGate.reduction_gate_ok
    MaureyCaratheodoryDag.ProductEmpiricalMeanVarianceWitness.product_empirical_var_ok
    MaureyCaratheodoryDag.ProbabilisticTupleMinimumAdapter.prob_tuple_min_ok

end SharpBounds
