import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Squarefree

namespace SharpBounds

/-- Smallest Richaud–Degert radicand d = m² + 1 (m ≥ 1, Squarefree d) Where x² − dy² = ±2 Is Unsolvable (d ≤ C) (`min{m^2 + 1 : m >= 1, Squarefree(m^2 + 1), forall x, y in Z, (x^2 - (m^2+1)*y^2) mod 5 notin {2, 3}} <= C  (26 -> 10)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Squarefree (m ^ 2 + 1) ∧ 2 ∣ (m ^ 2 + 1) ∧ (∀ x ∈ Finset.Icc 0 4, ((x ^ 2) % 5 ≠ 2 ∧ (x ^ 2) % 5 ≠ 3)) ∧ 5 ∣ (m ^ 2 + 1) ∧ ((m ^ 2 + 1 : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (10 : ℝ) := by
  refine ⟨3,by norm_num,by decide +kernel,by norm_num,?_,by norm_num,by norm_num⟩
  decide +kernel
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
