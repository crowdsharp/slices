import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimum Gap min_{a,b≥2} |2ᵃ − 5ᵇ| ≥ C Across Higher Powers of 2 and 5 (a ≤ 20, b ≤ 10) (`min_{2 <= a <= 20, 2 <= b <= 10} |2^a - 5^b| >= C  (sharp min = 3 at |2^7 - 5^3| = 128 - 125)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, 2 ≤ a ∧ a ≤ 20 ∧ 2 ≤ b ∧ b ≤ 10 → C ≤ |((2 ^ a : ℕ) : ℝ) - ((5 ^ b : ℕ) : ℝ)|

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (3) := by
  intro a b ⟨ha,ha',hb,hb'⟩
  interval_cases a <;> interval_cases b <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
