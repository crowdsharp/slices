import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Chebyshev's central binomial lower bound: `choose (2n) n ≥ C * 4^n / (2n + 1)` for all `n ≥ 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    C * ((4 : ℝ) ^ n / (2 * (n : ℝ) + 1)) ≤ (Nat.choose (2 * n) n : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n hn
  have hw : ∑ k ∈ Finset.range (2*n+1), Nat.choose (2*n) k ≤
      (2*n+1) * Nat.choose (2*n) n := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (2*n+1), Nat.choose (2*n) n :=
        Finset.sum_le_sum fun k _ => by
          simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using
            Nat.choose_le_middle k (2*n)
      _ = _ := by simp
  rw [Nat.sum_range_choose, pow_mul, show (2:ℕ)^2 = 4 by decide] at hw
  have hw' : (4:ℝ)^n ≤ (2*(n:ℝ)+1)*(Nat.choose (2*n) n:ℝ) := by exact_mod_cast hw
  simpa only [one_mul] using
    (div_le_iff₀ (by positivity : (0:ℝ)<2*(n:ℝ)+1)).mpr (by simpa only [mul_comm] using hw')

end SharpBounds

#print axioms SharpBounds.target_bound
