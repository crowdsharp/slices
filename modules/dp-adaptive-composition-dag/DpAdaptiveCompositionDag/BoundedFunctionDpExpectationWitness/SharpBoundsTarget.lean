import DpAdaptiveCompositionDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace DpAdaptiveCompositionDag.BoundedFunctionDpExpectationWitness


theorem bounded_fn_dp_expect_ok : DpAdaptiveCompositionDag.Specs.BoundedFunctionDpExpectationWitnessSpec := by
  classical
  intro n ε δ P Q g _ _ hg hDP
  let r (i : Fin n) := P i - Real.exp ε * Q i
  let S := Finset.univ.filter (fun i => 0 < r i)
  -- Use the positive excess set from CrowdSharp record #5892.
  have hs : (∑ i ∈ S, r i) ≤ δ := by
    dsimp only [r]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hDP S]
  have hsum : (∑ i, r i * g i) ≤ ∑ i ∈ S, r i := by
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : 0 < r i
    · rw [ite_eq_left h]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg i).2.2.2 h.le
    · rw [ite_eq_right h]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (hg i).2.2.1
  have he : (∑ i, r i * g i) =
      (∑ i, P i * g i) - Real.exp ε * (∑ i, Q i * g i) := by
    simp only [r, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [he] at hsum
  linarith only [hs,hsum]

end DpAdaptiveCompositionDag.BoundedFunctionDpExpectationWitness
