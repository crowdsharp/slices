import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Smallest primitive Pythagorean triple perimeter `a + b + c ≤ C` (`C = 12`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ Nat.Coprime a b ∧ a^2 + b^2 = c^2 ∧ ((a + b + c : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (12) := by
  exact ⟨3,4,5,by decide,by decide,by decide,by decide,by decide,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
