import BhatiaDavisSamuelsonDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace BhatiaDavisSamuelsonDag.CenteredSampleResidualZeroSumAdapter

theorem centered_res_zero_sum_ok : Specs.CenteredSampleResidualZeroSumAdapterSpec := by
  classical
  intro n x i xbar
  have hmean : xbar * ((n + 1 : ℕ) : ℝ) = ∑ j, x j := by
    exact div_mul_cancel₀ _ (by positivity)
  have hz : (∑ j, (x j - xbar)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_comm _ xbar, hmean, sub_self]
  have h := Finset.sum_erase_add Finset.univ (fun j => x j - xbar) (Finset.mem_univ i)
  linarith only [h, hz]

#print axioms centered_res_zero_sum_ok
end BhatiaDavisSamuelsonDag.CenteredSampleResidualZeroSumAdapter
