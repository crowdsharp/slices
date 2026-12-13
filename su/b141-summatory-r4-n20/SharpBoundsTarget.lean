import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Four-Square Summatory R₄(20) = ∑_{n≤20} r₄(n) (N = 20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 20, 8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors n), d : ℕ) : ℝ)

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

private theorem term6 : fourSquareTerm 6 = 96 := by decide +kernel

private theorem term7 : fourSquareTerm 7 = 64 := by decide +kernel

private theorem term8 : fourSquareTerm 8 = 24 := by decide +kernel

private theorem term9 : fourSquareTerm 9 = 104 := by decide +kernel

private theorem term10 : fourSquareTerm 10 = 144 := by decide +kernel


private theorem partial10 : fourSquareSum 10 = 568 := by
  rw [fourSquareStep (9 : ℕ), fourSquareStep (8 : ℕ), fourSquareStep (7 : ℕ), fourSquareStep (6 : ℕ), fourSquareStep (5 : ℕ), partial5, term6, term7, term8, term9, term10] <;> norm_num

private theorem term11 : fourSquareTerm 11 = 96 := by decide +kernel

private theorem term12 : fourSquareTerm 12 = 96 := by decide +kernel

private theorem term13 : fourSquareTerm 13 = 112 := by decide +kernel

private theorem term14 : fourSquareTerm 14 = 192 := by decide +kernel

private theorem term15 : fourSquareTerm 15 = 192 := by decide +kernel


private theorem partial15 : fourSquareSum 15 = 1256 := by
  rw [fourSquareStep (14 : ℕ), fourSquareStep (13 : ℕ), fourSquareStep (12 : ℕ), fourSquareStep (11 : ℕ), fourSquareStep (10 : ℕ), partial10, term11, term12, term13, term14, term15] <;> norm_num

private theorem term16 : fourSquareTerm 16 = 24 := by decide +kernel

private theorem term17 : fourSquareTerm 17 = 144 := by decide +kernel

private theorem term18 : fourSquareTerm 18 = 312 := by decide +kernel

private theorem term19 : fourSquareTerm 19 = 160 := by decide +kernel

private theorem term20 : fourSquareTerm 20 = 144 := by decide +kernel


private theorem partial20 : fourSquareSum 20 = 2040 := by
  rw [fourSquareStep (19 : ℕ), fourSquareStep (18 : ℕ), fourSquareStep (17 : ℕ), fourSquareStep (16 : ℕ), fourSquareStep (15 : ℕ), partial15, term16, term17, term18, term19, term20] <;> norm_num

theorem target_bound : target_pred (2040 : ℝ) := by
  change (2040 : ℝ) ≤ (fourSquareSum 20 : ℝ)
  norm_num [partial20]

end SharpBounds

#print axioms SharpBounds.target_bound
