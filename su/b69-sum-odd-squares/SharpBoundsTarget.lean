import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Sum of the first `n` odd numbers equals `n^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, C * ((n : ℝ) ^ 2) ≤ ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  have h (n : ℕ) : (n:ℝ)^2 = ∑ k ∈ Finset.range n, (2*(k:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith only [ih]
  intro n
  simpa only [one_mul] using (h n).le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
