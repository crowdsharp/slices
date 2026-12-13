import W11TrapezoidalPeanoN8Dag.Specs
import W11TrapezoidalPeanoN8Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN8Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN8Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN8Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 8 = 0 →
    (∀ j ∈ Finset.range 7, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 9, f j| ≤ (42 : ℝ)

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN8Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN8Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN8Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN8Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
