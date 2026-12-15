import WallisProductDag.Specs
import WallisProductDag.WallisStepRecurrenceAdapter
import WallisProductDag.LowerBracketRatioGtOneWitness
import WallisProductDag.UpperBracketRatioDecreaseWitness
import WallisProductDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def wallisProd (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (4 * (k : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1)

def target_conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    wallisProd n < wallisProd (n + 1) ∧
    (((2 * (n + 1) + 1 : ℕ) : ℝ) / ((2 * (n + 1) : ℕ) : ℝ)) * wallisProd (n + 1) <
      (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) * wallisProd n

theorem target_theorem : target_conjecture :=
  WallisProductDag.ReductionGate.reduction_gate_ok
    WallisProductDag.WallisStepRecurrenceAdapter.wallis_step_recurrence_ok
    WallisProductDag.LowerBracketRatioGtOneWitness.lower_bracket_ratio_ok
    WallisProductDag.UpperBracketRatioDecreaseWitness.upper_bracket_ratio_ok

#print axioms target_theorem

end SharpBounds
