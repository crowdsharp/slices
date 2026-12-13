import LpMinimaxDualityDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LpMinimaxDualityDag.WeakMinimaxInequalityAdapter

open Finset

theorem weak_minimax_ineq_ok : Specs.WeakMinimaxInequalityAdapterSpec := by
  intro m n A p q v₁ v₂ hp hpSum hq hqSum h₁ h₂
  calc
    v₁ = ∑ j, v₁ * q j := by rw [← mul_sum, hqSum, mul_one]
    _ ≤ ∑ j, (∑ i, p i * A i j) * q j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h₁ j) (hq j)
    _ = ∑ i, p i * (∑ j, A i j * q j) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ ≤ ∑ i, p i * v₂ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₂ i) (hp i)
    _ = v₂ := by rw [← sum_mul, hpSum, one_mul]

#print axioms weak_minimax_ineq_ok
end LpMinimaxDualityDag.WeakMinimaxInequalityAdapter
