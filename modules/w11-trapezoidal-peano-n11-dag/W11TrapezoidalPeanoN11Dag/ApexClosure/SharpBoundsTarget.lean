import W11TrapezoidalPeanoN11Dag.Specs
import W11TrapezoidalPeanoN11Dag.DiscretePeanoKernelGreenIdentityAdapter
import W11TrapezoidalPeanoN11Dag.WeightedSecondDifferenceTriangleBoundWitness
import W11TrapezoidalPeanoN11Dag.PeanoKernelTotalMassExactEvaluationAdapter
import W11TrapezoidalPeanoN11Dag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ f : ℕ → ℝ,
    f 0 = 0 → f 11 = 0 →
    (∀ j ∈ Finset.range 10, |f (j + 2) - 2 * f (j + 1) + f j| ≤ 1) →
    |∑ j ∈ Finset.range 12, f j| ≤ (110 : ℝ)

theorem target_theorem : target_conjecture :=
  W11TrapezoidalPeanoN11Dag.ReductionGate.reduction_gate_ok
    W11TrapezoidalPeanoN11Dag.DiscretePeanoKernelGreenIdentityAdapter.peano_green_id_ok
    W11TrapezoidalPeanoN11Dag.WeightedSecondDifferenceTriangleBoundWitness.second_diff_tri_ok
    W11TrapezoidalPeanoN11Dag.PeanoKernelTotalMassExactEvaluationAdapter.peano_mass_eval_ok

end SharpBounds
