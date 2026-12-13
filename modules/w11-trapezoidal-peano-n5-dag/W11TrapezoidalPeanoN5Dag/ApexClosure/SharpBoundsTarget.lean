import W11TrapezoidalPeanoN5Dag.Specs
import W11TrapezoidalPeanoN5Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN5Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN5Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN5Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 5 = 0 →
    (∀ j ∈ Finset.range 4, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 6, f j| ≤ (10 : ℝ)

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN5Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN5Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN5Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN5Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
