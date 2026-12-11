import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Classical

namespace SharpBounds

/-- Finite Bessel inequality on `ℝ^n`: projecting onto the first `m ≤ n` coordinates satisfies `∑_{i<m} x_i^2 ≤ C * ∑_{i<n} x_i^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n m : ℕ) (x : Fin n → ℝ), m ≤ n →
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), (x i) ^ 2 ≤ C * ∑ i : Fin n, (x i) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro n m x h
  rw [one_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg (x i))
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
