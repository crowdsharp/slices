import Subcubic.PrimeGridBounds
import Mathlib.Algebra.BigOperators.Module

/-! Finite summation by parts retains just one uniform prefix error for
nonnegative decreasing step weights. No differentiability premise is needed. -/
namespace Subcubic
open Finset
open scoped BigOperators

theorem sum_mul_prefix_identity (w f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, w i*f i) =
      w (n-1)*(∑ i ∈ range n, f i) +
        ∑ i ∈ range (n-1), (w i-w (i+1))*(∑ j ∈ range (i+1), f j) := by
  have h := Finset.sum_range_by_parts w f n
  simp only [smul_eq_mul] at h
  rw [h]
  simp_rw [sub_mul, sum_sub_distrib]
  ring

theorem sum_decreasing_differences (w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w i-w (i+1))) = w 0-w n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem decreasing_step_prefix_comparison {w f g : ℕ → ℝ} {E : ℝ} {n : ℕ}
    (hn : 0 < n) (hw : 0 ≤ w (n-1))
    (hstep : ∀ i < n-1, w (i+1) ≤ w i)
    (hprefix : ∀ m, 0 < m → m ≤ n →
      (∑ i ∈ range m, f i) ≤ (∑ i ∈ range m, g i)+E) :
    (∑ i ∈ range n, w i*f i) ≤ (∑ i ∈ range n, w i*g i)+E*w 0 := by
  have hlast := mul_le_mul_of_nonneg_left (hprefix n hn le_rfl) hw
  have hsum : (∑ i ∈ range (n-1), (w i-w (i+1))*(∑ j ∈ range (i+1), f j)) ≤
      ∑ i ∈ range (n-1), (w i-w (i+1))*((∑ j ∈ range (i+1), g j)+E) := by
    apply sum_le_sum
    intro i hi
    have hin := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (hprefix (i+1) (by omega) (by omega))
      (sub_nonneg.mpr (hstep i hin))
  rw [sum_mul_prefix_identity w f n, sum_mul_prefix_identity w g n]
  have h := add_le_add hlast hsum
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, sum_decreasing_differences] at h
  convert h using 1
  ring

theorem sum_successive_differences (G : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (G (i+1)-G i)) = G n-G 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

end Subcubic
