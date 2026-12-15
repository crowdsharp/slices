import W11TrapezoidalPeanoN10Dag.Specs
import W11TrapezoidalPeanoN10Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN10Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN10Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN10Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 10 = 0 →
    (∀ j ∈ Finset.range 9, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 11, f j| ≤ ((165 : ℝ) / (2 : ℝ))

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN10Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN10Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN10Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN10Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
