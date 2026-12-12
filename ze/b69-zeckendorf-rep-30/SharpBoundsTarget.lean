import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Zeckendorf non-adjacent Fibonacci sum verification for `1 ≤ n ≤ C` (`C = 30`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C →
    ∃ S : Finset (Fin 7),
      (∀ i ∈ S, ∀ j ∈ S, i.1 + 1 ≠ j.1) ∧
      (∑ i ∈ S, Nat.fib (i.1 + 2)) = n

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (33) := by
  intro n hlo hhi
  have hn : n ≤ 33 := by exact_mod_cast hhi
  interval_cases n
  · exact ⟨{0},by decide,by decide⟩
  · exact ⟨{1},by decide,by decide⟩
  · exact ⟨{2},by decide,by decide⟩
  · exact ⟨{0,2},by decide,by decide⟩
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{0,3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{4},by decide,by decide⟩
  · exact ⟨{0,4},by decide,by decide⟩
  · exact ⟨{1,4},by decide,by decide⟩
  · exact ⟨{2,4},by decide,by decide⟩
  · exact ⟨{0,2,4},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{0,5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{2,5},by decide,by decide⟩
  · exact ⟨{0,2,5},by decide,by decide⟩
  · exact ⟨{3,5},by decide,by decide⟩
  · exact ⟨{0,3,5},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{6},by decide,by decide⟩
  · exact ⟨{0,6},by decide,by decide⟩
  · exact ⟨{1,6},by decide,by decide⟩
  · exact ⟨{2,6},by decide,by decide⟩
  · exact ⟨{0,2,6},by decide,by decide⟩
  · exact ⟨{3,6},by decide,by decide⟩
  · exact ⟨{0,3,6},by decide,by decide⟩
  · exact ⟨{1,3,6},by decide,by decide⟩
  · exact ⟨{4,6},by decide,by decide⟩
  · exact ⟨{0,4,6},by decide,by decide⟩
  · exact ⟨{1,4,6},by decide,by decide⟩
  · exact ⟨{2,4,6},by decide,by decide⟩
  · exact ⟨{0,2,4,6},by decide,by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
