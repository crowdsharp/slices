import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Exact randomized Quicksort expected comparisons at `n = 10`: `2*(n+1)*H_n - 4*n ≥ C` (`≈ 24.4373`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 10
  C ≤ 2 * ((n : ℝ) + 1) * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - 4 * (n : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (30791/1260) := by
  unfold target_pred
  dsimp only
  have hs : Finset.Icc (1:ℕ) 10 = {1,2,3,4,5,6,7,8,9,10} := by decide +kernel
  rw [hs]
  norm_num [Finset.sum_insert]

end SharpBounds

#print axioms SharpBounds.target_bound
