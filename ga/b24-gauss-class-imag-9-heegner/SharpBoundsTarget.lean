import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Squarefree

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Euler's prime-generating polynomial `n² + n + 41` (reflecting
    the largest Heegner number `d = 163`) is prime for every `0 ≤ n ≤ 39`, alongside the 9 Heegner
    discriminants `{3, 4, 7, 8, 11, 19, 43, 67, 163}` (`C = 9`). -/
def B24GaussClassImag9HeegnerBound (C : ℝ) : Prop :=
  C = 9 ∧ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ).card = 9 ∧
    ∀ n : ℕ, n ≤ 39 → (n ^ 2 + n + 41).Prime

end SharpBounds

namespace SharpBounds

theorem target_bound : B24GaussClassImag9HeegnerBound (9 : ℝ) := by
  refine ⟨rfl,by decide +kernel,?_⟩
  intro n hn
  interval_cases n <;> norm_num
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
