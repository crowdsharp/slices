import YaoMinimaxLowerDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace YaoMinimaxLowerDag.BilinearCostSumSwapAdapter


theorem bilinear_cost_swap_ok : YaoMinimaxLowerDag.Specs.BilinearCostSumSwapAdapterSpec := by
  intro A X cost p μ
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => by ac_rfl

end YaoMinimaxLowerDag.BilinearCostSumSwapAdapter
