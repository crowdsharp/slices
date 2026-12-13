import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale N vs. Four-Square Summatory R₄(N) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  10 ≤ x ∧ 1 ≤ y ∧ ∃ N ∈ ({10, 25, 50} : Finset ℕ), (N : ℝ) ≤ x ∧ y ≤ ((∑ n ∈ Finset.Icc 1 N, 8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors n), d : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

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

private theorem term21 : fourSquareTerm 21 = 256 := by decide +kernel

private theorem term22 : fourSquareTerm 22 = 288 := by decide +kernel

private theorem term23 : fourSquareTerm 23 = 192 := by decide +kernel

private theorem term24 : fourSquareTerm 24 = 96 := by decide +kernel

private theorem term25 : fourSquareTerm 25 = 248 := by decide +kernel


private theorem partial25 : fourSquareSum 25 = 3120 := by
  rw [fourSquareStep (24 : ℕ), fourSquareStep (23 : ℕ), fourSquareStep (22 : ℕ), fourSquareStep (21 : ℕ), fourSquareStep (20 : ℕ), partial20, term21, term22, term23, term24, term25] <;> norm_num

private theorem term26 : fourSquareTerm 26 = 336 := by decide +kernel

private theorem term27 : fourSquareTerm 27 = 320 := by decide +kernel

private theorem term28 : fourSquareTerm 28 = 192 := by decide +kernel

private theorem term29 : fourSquareTerm 29 = 240 := by decide +kernel

private theorem term30 : fourSquareTerm 30 = 576 := by decide +kernel


private theorem partial30 : fourSquareSum 30 = 4784 := by
  rw [fourSquareStep (29 : ℕ), fourSquareStep (28 : ℕ), fourSquareStep (27 : ℕ), fourSquareStep (26 : ℕ), fourSquareStep (25 : ℕ), partial25, term26, term27, term28, term29, term30] <;> norm_num

private theorem term31 : fourSquareTerm 31 = 256 := by decide +kernel

private theorem term32 : fourSquareTerm 32 = 24 := by decide +kernel

private theorem term33 : fourSquareTerm 33 = 384 := by decide +kernel

private theorem term34 : fourSquareTerm 34 = 432 := by decide +kernel

private theorem term35 : fourSquareTerm 35 = 384 := by decide +kernel


private theorem partial35 : fourSquareSum 35 = 6264 := by
  rw [fourSquareStep (34 : ℕ), fourSquareStep (33 : ℕ), fourSquareStep (32 : ℕ), fourSquareStep (31 : ℕ), fourSquareStep (30 : ℕ), partial30, term31, term32, term33, term34, term35] <;> norm_num

private theorem term36 : fourSquareTerm 36 = 312 := by decide +kernel

private theorem term37 : fourSquareTerm 37 = 304 := by decide +kernel

private theorem term38 : fourSquareTerm 38 = 480 := by decide +kernel

private theorem term39 : fourSquareTerm 39 = 448 := by decide +kernel

private theorem term40 : fourSquareTerm 40 = 144 := by decide +kernel


private theorem partial40 : fourSquareSum 40 = 7952 := by
  rw [fourSquareStep (39 : ℕ), fourSquareStep (38 : ℕ), fourSquareStep (37 : ℕ), fourSquareStep (36 : ℕ), fourSquareStep (35 : ℕ), partial35, term36, term37, term38, term39, term40] <;> norm_num

private theorem term41 : fourSquareTerm 41 = 336 := by decide +kernel

private theorem term42 : fourSquareTerm 42 = 768 := by decide +kernel

private theorem term43 : fourSquareTerm 43 = 352 := by decide +kernel

private theorem term44 : fourSquareTerm 44 = 288 := by decide +kernel

private theorem term45 : fourSquareTerm 45 = 624 := by decide +kernel


private theorem partial45 : fourSquareSum 45 = 10320 := by
  rw [fourSquareStep (44 : ℕ), fourSquareStep (43 : ℕ), fourSquareStep (42 : ℕ), fourSquareStep (41 : ℕ), fourSquareStep (40 : ℕ), partial40, term41, term42, term43, term44, term45] <;> norm_num

private theorem term46 : fourSquareTerm 46 = 576 := by decide +kernel

private theorem term47 : fourSquareTerm 47 = 384 := by decide +kernel

private theorem term48 : fourSquareTerm 48 = 96 := by decide +kernel

private theorem term49 : fourSquareTerm 49 = 456 := by decide +kernel

private theorem term50 : fourSquareTerm 50 = 744 := by decide +kernel


private theorem partial50 : fourSquareSum 50 = 12576 := by
  rw [fourSquareStep (49 : ℕ), fourSquareStep (48 : ℕ), fourSquareStep (47 : ℕ), fourSquareStep (46 : ℕ), fourSquareStep (45 : ℕ), partial45, term46, term47, term48, term49, term50] <;> norm_num

theorem target_point : pareto_pred (50 : ℝ) (12576 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 50, by simp, le_rfl, ?_⟩
  change (12576 : ℝ) ≤ (fourSquareSum 50 : ℝ)
  norm_num [partial50]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
