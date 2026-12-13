import WallisProductDag.Specs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
namespace WallisProductDag.WallisStepRecurrenceAdapter
open WallisProductDag.Specs
theorem wallis_step_recurrence_ok : WallisStepRecurrenceAdapterSpec := by
  intro n
  unfold wallisProd
  constructor
  · apply Finset.prod_pos
    intro k hk
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact div_pos (by nlinarith) (by nlinarith)
  · exact Finset.prod_Icc_succ_top (Nat.succ_pos n) _
#print axioms wallis_step_recurrence_ok
end WallisProductDag.WallisStepRecurrenceAdapter
