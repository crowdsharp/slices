import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Expected triangle count coefficient in `G(n, p)`: `Nat.choose n 3 ≥ C * n*(n-1)*(n-2)` for `n ≥ 3` (`C = 1/6`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    C * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ (Nat.choose n 3 : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1/6 : ℝ) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 k]
  have hNat := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ k+3 by omega)
  rw [show k+3-3 = k by omega] at hNat
  have hReal : (Nat.choose (k+3) 3 : ℝ) * 6 * (k.factorial : ℝ) = (k+3).factorial := by
    rw [show (3 : ℕ).factorial = 6 by decide] at hNat
    exact_mod_cast hNat
  have hFact : ((k+3).factorial : ℝ) =
      ((k:ℝ)+3) * ((k:ℝ)+2) * ((k:ℝ)+1) * (k.factorial : ℝ) := by
    change (((k+1+1+1).factorial : ℕ) : ℝ) = _
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hFact] at hReal
  have hc := mul_right_cancel₀ (show (k.factorial : ℝ) ≠ 0 by positivity) hReal
  push_cast
  nlinarith only [hc]

end SharpBounds

#print axioms SharpBounds.target_bound
