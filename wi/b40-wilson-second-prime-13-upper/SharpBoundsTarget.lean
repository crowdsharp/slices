import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Second Wilson Prime p > 5 Satisfying p² ∣ ((p − 1)! + 1) (p ≤ C) (`min{p > 5 prime : p^2 | ((p - 1)! + 1)} <= C  (563 -> sharp 13)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, 5 < p ∧ Nat.Prime p ∧ p ^ 2 ∣ (Nat.factorial (p - 1) + 1) ∧ (p : ℝ) ≤ C

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 13 := by
  exact ⟨13,by decide,by decide,by decide +kernel,by norm_num⟩
end SharpBounds
#print axioms SharpBounds.target_bound
