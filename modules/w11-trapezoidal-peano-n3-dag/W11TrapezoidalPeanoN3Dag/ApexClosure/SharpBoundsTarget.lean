import W11TrapezoidalPeanoN3Dag.Specs
import W11TrapezoidalPeanoN3Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN3Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN3Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN3Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 3 = 0 →
    (∀ j ∈ Finset.range 2, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 4, f j| ≤ (2 : ℝ)

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN3Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN3Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN3Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN3Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
