import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Unbroken Rabinowitsch prime run length `C` for `n² + n + 5` (`Δ = -19`, `C = 4` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ L : ℕ, C ≤ (L : ℝ) ∧ ∀ n < L, Nat.Prime (n ^ 2 + n + 5)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4) := by
  refine ⟨4, by norm_num, ?_⟩
  intro n hn
  interval_cases n <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
