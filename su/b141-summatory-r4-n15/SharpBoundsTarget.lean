import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Four-Square Summatory R₄(15) = ∑_{n≤15} r₄(n) (N = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 15, 8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors n), d : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

/-- The divisor expression for the four-square representation count. -/
private def fourSquareTerm (n : ℕ) : ℕ :=
  8 * ∑ d ∈ (Nat.divisors n).filter (fun d => ¬4 ∣ d), d

private def fourSquareSum (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, fourSquareTerm k

private theorem appendInterval (a b : ℕ) (hab : a ≤ b) :
    fourSquareSum b = fourSquareSum a + ∑ k ∈ Finset.Ico (a + 1) (b + 1), fourSquareTerm k := by
  unfold fourSquareSum
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
  exact (Finset.sum_Ico_consecutive fourSquareTerm (by omega : 1 ≤ a + 1)
    (by omega : a + 1 ≤ b + 1)).symm

private theorem partial0 : fourSquareSum 0 = 0 := by simp [fourSquareSum]

private theorem partial5 : fourSquareSum 5 = 136 := by
  rw [appendInterval 0 5 (by decide), partial0]
  decide +kernel

private theorem partial10 : fourSquareSum 10 = 568 := by
  rw [appendInterval 5 10 (by decide), partial5]
  decide +kernel

private theorem partial15 : fourSquareSum 15 = 1256 := by
  rw [appendInterval 10 15 (by decide), partial10]
  decide +kernel

theorem target_bound : target_pred (1256 : ℝ) := by
  change (1256 : ℝ) ≤ (fourSquareSum 15 : ℝ)
  norm_num [partial15]

end SharpBounds

#print axioms SharpBounds.target_bound
