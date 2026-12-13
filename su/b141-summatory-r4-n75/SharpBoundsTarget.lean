import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Four-Square Summatory R₄(75) = ∑_{n≤75} r₄(n) (N = 75). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 75, 8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors n), d : ℕ) : ℝ)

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

private theorem partial20 : fourSquareSum 20 = 2040 := by
  rw [appendInterval 15 20 (by decide), partial15]
  decide +kernel

private theorem partial25 : fourSquareSum 25 = 3120 := by
  rw [appendInterval 20 25 (by decide), partial20]
  decide +kernel

private theorem partial30 : fourSquareSum 30 = 4784 := by
  rw [appendInterval 25 30 (by decide), partial25]
  decide +kernel

private theorem partial35 : fourSquareSum 35 = 6264 := by
  rw [appendInterval 30 35 (by decide), partial30]
  decide +kernel

private theorem partial40 : fourSquareSum 40 = 7952 := by
  rw [appendInterval 35 40 (by decide), partial35]
  decide +kernel

private theorem partial45 : fourSquareSum 45 = 10320 := by
  rw [appendInterval 40 45 (by decide), partial40]
  decide +kernel

private theorem partial50 : fourSquareSum 50 = 12576 := by
  rw [appendInterval 45 50 (by decide), partial45]
  decide +kernel

private theorem partial55 : fourSquareSum 55 = 15456 := by
  rw [appendInterval 50 55 (by decide), partial50]
  decide +kernel

private theorem partial60 : fourSquareSum 60 = 18064 := by
  rw [appendInterval 55 60 (by decide), partial55]
  decide +kernel

private theorem partial65 : fourSquareSum 65 = 20856 := by
  rw [appendInterval 60 65 (by decide), partial60]
  decide +kernel

private theorem partial70 : fourSquareSum 70 = 24904 := by
  rw [appendInterval 65 70 (by decide), partial65]
  decide +kernel

private theorem partial75 : fourSquareSum 75 = 28288 := by
  rw [appendInterval 70 75 (by decide), partial70]
  decide +kernel

theorem target_bound : target_pred (28288 : ℝ) := by
  change (28288 : ℝ) ≤ (fourSquareSum 75 : ℝ)
  norm_num [partial75]

end SharpBounds

#print axioms SharpBounds.target_bound
