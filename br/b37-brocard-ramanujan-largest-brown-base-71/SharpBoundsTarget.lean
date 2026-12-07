import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Largest Known Brown–Ramanujan Square Base m ≥ C Solving n! + 1 = m² (`exists n, m >= 1, n! + 1 = m^2 and m >= C  (7! + 1 = 5041 = 71^2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n m : ℕ, 1 ≤ n ∧ Nat.factorial n + 1 = m ^ 2 ∧ C ≤ (m : ℝ)

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 71 := by
  exact ⟨7,71,by decide,by decide,by norm_num⟩
end SharpBounds
#print axioms SharpBounds.target_bound
