import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.VecNotation

namespace SharpBounds

/-- Waring's `g(3) = 9` benchmark on `0 ≤ n ≤ 50` (every `n ≤ 50` is a sum of 9 cubes, `9 ≤ C`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ C ∧ ∀ n : ℕ, n ≤ 50 → ∃ f : Fin k → ℕ, (∑ i : Fin k, (f i) ^ 3) = n

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (9) := by
  refine ⟨9,by norm_num,?_⟩
  intro n hn
  interval_cases n
  · exact ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![1, 1, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![1, 1, 1, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![1, 1, 1, 1, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![1, 1, 1, 1, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![1, 1, 1, 1, 1, 1, 0, 0, 0], by decide⟩
  · exact ⟨![1, 1, 1, 1, 1, 1, 1, 0, 0], by decide⟩
  · exact ⟨![2, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 1, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 1, 1, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 1, 1, 1, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 1, 1, 1, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 1, 1, 1, 1, 1, 0, 0, 0], by decide⟩
  · exact ⟨![2, 1, 1, 1, 1, 1, 1, 0, 0], by decide⟩
  · exact ⟨![2, 1, 1, 1, 1, 1, 1, 1, 0], by decide⟩
  · exact ⟨![2, 2, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 1, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 1, 1, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 1, 1, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 1, 1, 1, 1, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 1, 1, 1, 1, 1, 0, 0], by decide⟩
  · exact ⟨![2, 2, 1, 1, 1, 1, 1, 1, 0], by decide⟩
  · exact ⟨![2, 2, 1, 1, 1, 1, 1, 1, 1], by decide⟩
  · exact ⟨![2, 2, 2, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 1, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 1, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 1, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 1, 1, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 1, 1, 1, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 1, 1, 1, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 1, 1, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 1, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 1, 1, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 1, 1, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 1, 1, 1, 1, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 2, 0, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 2, 1, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 2, 1, 1, 0, 0], by decide⟩
  · exact ⟨![3, 2, 2, 0, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 2, 1, 0, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 2, 1, 1, 0, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 2, 1, 1, 1, 0, 0, 0], by decide⟩
  · exact ⟨![3, 2, 2, 1, 1, 1, 1, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 2, 2, 0, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 2, 2, 1, 0, 0], by decide⟩
  · exact ⟨![2, 2, 2, 2, 2, 2, 1, 1, 0], by decide⟩

end SharpBounds

#print axioms SharpBounds.target_bound
