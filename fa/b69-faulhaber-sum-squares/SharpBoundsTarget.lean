import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Sum-of-squares formula `C * n*(n+1)*(2n+1) ≤ 6 * ∑_{k=1}^n k^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, C * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) ≤ 6 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds

private theorem rangeStep (n : ℕ) : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
  ext k
  simp only [Finset.mem_Icc,Finset.mem_insert]
  omega

theorem target_bound : target_pred (1) := by
  have h (n : ℕ) : (n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1) = 6*∑ k ∈ Finset.Icc 1 n,(k:ℝ)^2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [rangeStep,Finset.sum_insert (by simp [Finset.mem_Icc])]
      push_cast
      nlinarith only [ih]
  intro n
  simpa only [one_mul] using (h n).le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
