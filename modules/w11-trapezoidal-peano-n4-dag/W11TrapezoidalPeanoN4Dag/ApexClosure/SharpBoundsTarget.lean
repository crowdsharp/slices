import W11TrapezoidalPeanoN4Dag.Specs
import W11TrapezoidalPeanoN4Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN4Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN4Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN4Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 4 = 0 →
    (∀ j ∈ Finset.range 3, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 5, f j| ≤ (5 : ℝ)

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN4Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN4Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN4Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN4Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
