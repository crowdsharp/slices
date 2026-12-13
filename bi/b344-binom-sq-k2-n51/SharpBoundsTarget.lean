import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Weighted Squared Binomial Σ k^2 C(51, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (51 + 1), ((k : ℝ) ^ 2) * (((Nat.choose 51 k) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem weighted_choose_square (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), (k : ℝ) ^ 2 * (((n + 1).choose k : ℕ) : ℝ) ^ 2) =
      ((n + 1 : ℕ) : ℝ) ^ 2 * (((2 * n).choose n : ℕ) : ℝ) := by
  have h : (∑ k ∈ Finset.range (n + 2), k ^ 2 * ((n + 1).choose k) ^ 2) =
      (n + 1) ^ 2 * (2 * n).choose n := by
    rw [Finset.sum_range_succ', ← Nat.sum_range_choose_sq, Finset.mul_sum]
    simp only [Nat.zero_pow (by decide : (0 : ℕ) < 2), Nat.zero_mul, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← mul_pow, ← mul_pow, Nat.mul_comm (k + 1), ← Nat.add_one_mul_choose_eq]
  exact_mod_cast h

theorem target_bound : target_pred (262418387163012466863847305362856 : ℝ) := by
  unfold target_pred
  rw [weighted_choose_square 50]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
