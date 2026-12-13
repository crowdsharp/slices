import W11TrapezoidalPeanoN7Dag.Specs
import W11TrapezoidalPeanoN7Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN7Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN7Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN7Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 7 = 0 →
    (∀ j ∈ Finset.range 6, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 8, f j| ≤ (28 : ℝ)

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN7Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN7Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN7Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN7Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
