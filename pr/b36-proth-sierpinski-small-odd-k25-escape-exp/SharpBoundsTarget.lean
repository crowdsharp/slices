import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- First-Prime Escape Exponent max_{k≤25 odd} min{n ≥ 1 : k·2ⁿ + 1 Prime} ≥ C (`max_{1 <= k <= 25 odd} min{n >= 1 : k * 2^n + 1 is prime} >= C  (sharp max = 6 at k = 19 -> 1217)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ k n : ℕ, 1 ≤ k ∧ k ≤ 25 ∧ k % 2 = 1 ∧ 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1) ∧ (∀ m : ℕ, 1 ≤ m ∧ m < n → ¬ Nat.Prime (k * 2 ^ m + 1)) ∧ C ≤ (n : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (6) := by
  refine ⟨19,6,by decide,by decide,by decide,by decide,by norm_num,?_,le_rfl⟩
  rintro m ⟨lo,hi⟩
  interval_cases m <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
