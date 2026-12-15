import W11TrapezoidalPeanoN12Dag.Specs
import W11TrapezoidalPeanoN12Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN12Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN12Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN12Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 12 = 0 →
    (∀ j ∈ Finset.range 11, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 13, f j| ≤ (143 : ℝ)

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN12Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN12Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN12Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN12Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
