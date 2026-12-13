import CompressedSensingCoherenceDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CompressedSensingCoherenceDag.SupportReverseTriangleL1Adapter


theorem support_rev_triangle_ok : CompressedSensingCoherenceDag.Specs.SupportReverseTriangleL1AdapterSpec := by
  classical
  intro N x y
  dsimp only
  intro h
  have htriangle :
      (∑ j : Fin N, (|x j| + |y j - x j|)) ≤
        ∑ j : Fin N, (|y j| + 2 * (if x j ≠ 0 then |y j - x j| else 0)) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : x j = 0
    · simp [hj]
    · rw [ite_eq_left hj]
      have ht := abs_add_le (y j) (-(y j - x j))
      have hr : y j + -(y j - x j) = x j := by ring
      rw [hr, abs_neg] at ht
      linarith only [ht]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at htriangle
  linarith only [h, htriangle]

end CompressedSensingCoherenceDag.SupportReverseTriangleL1Adapter
