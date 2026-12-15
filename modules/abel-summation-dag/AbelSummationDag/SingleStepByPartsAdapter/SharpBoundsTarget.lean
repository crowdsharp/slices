import AbelSummationDag.Specs
import Mathlib.Tactic.Ring
namespace AbelSummationDag.SingleStepByPartsAdapter
open AbelSummationDag.Specs
theorem single_step_by_parts_ok : SingleStepByPartsAdapterSpec := by
  intro a b k
  unfold partialSumSeq
  rw [Finset.sum_range_succ (n := k + 1)]
  ring
#print axioms single_step_by_parts_ok
end AbelSummationDag.SingleStepByPartsAdapter
