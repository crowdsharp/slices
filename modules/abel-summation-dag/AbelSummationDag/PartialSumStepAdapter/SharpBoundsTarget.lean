import AbelSummationDag.Specs
namespace AbelSummationDag.PartialSumStepAdapter
open AbelSummationDag.Specs
theorem partial_sum_step_ok : PartialSumStepRecurrenceAdapterSpec := by
  intro a
  exact ⟨by simp [partialSumSeq], fun k => Finset.sum_range_succ a (k + 1)⟩
#print axioms partial_sum_step_ok
end AbelSummationDag.PartialSumStepAdapter
