import BrunTitchmarsh.JArithmetic
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Exact discrete partial summation for the manuscript's Selberg J sum. -/
namespace BrunTitchmarsh
open Finset

theorem jSum_partial_summation (M N : ℕ) :
    jSum M ((N + 1 : ℕ) : ℝ) = jCount M ((N + 1 : ℕ) : ℝ) / (N + 1 : ℕ) +
      ∑ k ∈ range N, jCount M ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ)) := by
  induction N with
  | zero => simp [jSum_eq_sum, jCount]
  | succ N ih =>
    rw [jSum_nat_succ M (N + 1), ih, jCount_nat_succ M (N + 1), sum_range_succ]
    push_cast
    have hn1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

noncomputable def jResidual (M n : ℕ) : ℝ := jCount M (n : ℝ) - density M * n

noncomputable def jConstant (M : ℕ) : ℝ :=
  ∑' k : ℕ, jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))

theorem harmonic_cast_succ (N : ℕ) :
    (harmonic (N + 1) : ℝ) = 1 + ∑ k ∈ range N, 1 / ((k + 2 : ℕ) : ℝ) := by
  rw [harmonic, sum_range_succ']
  push_cast
  simp only [Nat.cast_zero, zero_add, inv_one, one_div]
  ring

theorem jSum_residual_identity (M N : ℕ) :
    jSum M ((N + 1 : ℕ) : ℝ) - density M * (harmonic (N + 1) : ℝ) =
      jResidual M (N + 1) / (N + 1 : ℕ) +
        ∑ k ∈ range N, jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ)) := by
  rw [jSum_partial_summation, harmonic_cast_succ]
  have hterm (k : ℕ) :
      jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ)) =
      jCount M ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ)) -
        density M * (1 / ((k + 2 : ℕ) : ℝ)) := by
    unfold jResidual
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hterm]
  rw [sum_sub_distrib, ← mul_sum]
  unfold jResidual
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end BrunTitchmarsh
