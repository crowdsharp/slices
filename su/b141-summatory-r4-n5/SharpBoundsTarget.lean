import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Four-Square Summatory R₄(5) = ∑_{n≤5} r₄(n) (N = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 5, 8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors n), d : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

/-- The divisor expression for the four-square representation count. -/
private def fourSquareTerm (n : ℕ) : ℕ :=
  8 * ∑ d ∈ (Nat.divisors n).filter (fun d => ¬4 ∣ d), d

private def fourSquareSum (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, fourSquareTerm k

private theorem fourSquareStep (n : ℕ) :
    fourSquareSum (n+1) = fourSquareSum n + fourSquareTerm (n+1) :=
  Finset.sum_Icc_succ_top (by omega) _

private theorem partial0 : fourSquareSum 0 = 0 := by simp [fourSquareSum]

private theorem term1 : fourSquareTerm 1 = 8 := by decide +kernel

private theorem term2 : fourSquareTerm 2 = 24 := by decide +kernel

private theorem term3 : fourSquareTerm 3 = 32 := by decide +kernel

private theorem term4 : fourSquareTerm 4 = 24 := by decide +kernel

private theorem term5 : fourSquareTerm 5 = 48 := by decide +kernel


private theorem partial5 : fourSquareSum 5 = 136 := by
  rw [fourSquareStep (4 : ℕ), fourSquareStep (3 : ℕ), fourSquareStep (2 : ℕ), fourSquareStep (1 : ℕ), fourSquareStep (0 : ℕ), partial0, term1, term2, term3, term4, term5] <;> norm_num

theorem target_bound : target_pred (136 : ℝ) := by
  change (136 : ℝ) ≤ (fourSquareSum 5 : ℝ)
  norm_num [partial5]

end SharpBounds

#print axioms SharpBounds.target_bound
