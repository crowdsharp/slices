import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Minimum Certified Number of Positive Sixth Powers Summing to a Sixth Power (Subba Rao 1934: m ≤ 7) (`sixth-power-equal-one-sixth-min-terms`):
    Smallest certified number of positive 6th powers summing to a single positive 6th power. -/
def target_prop (C : ℝ) : Prop :=
  (6 : ℝ) ≤ C ∧
  ∃ (m : ℕ) (a : Fin m → ℕ) (b : ℕ),
    2 ≤ m ∧ (m : ℝ) ≤ C ∧ 1 ≤ b ∧ (∀ i, 1 ≤ a i) ∧
    (∑ i : Fin m, (a i) ^ 6) = b ^ 6

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (7) := by
  let a : Fin 7 → ℕ := ![74,234,402,474,702,894,1077]
  refine ⟨by norm_num, 7, a, 1141, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    decide
end SharpBounds

#print axioms SharpBounds.target_bound
