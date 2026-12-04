import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite Abel bounds with both endpoint errors and all interior variation.
The error scale is expressed in the same units as the cumulative measure. -/
namespace TwinJacobsthal.Pass126
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def variationCost (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  |w 0| + |w n| + ∑ k ∈ Finset.range n, |w (k + 1) - w k|

theorem finite_abel_identity (w e : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), w k * (e (k + 1) - e k)) =
      w n * e (n + 1) - w 0 * e 0 +
        ∑ k ∈ Finset.range n, (w k - w (k + 1)) * e (k + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem finite_abel_error (w e : ℕ → ℝ) (n : ℕ) (eps : ℝ)
    (h : ∀ k ≤ n + 1, |e k| ≤ eps) :
    |∑ k ∈ Finset.range (n + 1), w k * (e (k + 1) - e k)| ≤
      eps * variationCost w n := by
  rw [finite_abel_identity]
  have h0 : |w 0 * e 0| ≤ |w 0| * eps := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h 0 (by omega)) (abs_nonneg _)
  have hn : |w n * e (n + 1)| ≤ |w n| * eps := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h (n + 1) le_rfl) (abs_nonneg _)
  have hs : |∑ k ∈ Finset.range n, (w k - w (k + 1)) * e (k + 1)| ≤
      ∑ k ∈ Finset.range n, |w (k + 1) - w k| * eps := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul, abs_sub_comm (w k)]
    exact mul_le_mul_of_nonneg_left (h (k + 1) (by have := Finset.mem_range.mp hk; omega))
      (abs_nonneg _)
  have ht := abs_add_le (w n * e (n + 1) - w 0 * e 0)
    (∑ k ∈ Finset.range n, (w k - w (k + 1)) * e (k + 1))
  have he : |w n * e (n + 1) - w 0 * e 0| ≤ |w n * e (n + 1)| + |w 0 * e 0| := by
    simpa using abs_sub_le (w n * e (n + 1)) 0 (w 0 * e 0)
  rw [← Finset.sum_mul] at hs
  unfold variationCost
  nlinarith only [ht, he, hs, h0, hn]

/-- The centering constant cancels, so one common Mertens constant contributes
no extra error for each bin. -/
theorem cumulative_weighted_error (w A B : ℕ → ℝ) (n : ℕ) (c eps : ℝ)
    (h : ∀ k ≤ n + 1, |A k - B k - c| ≤ eps) :
    |(∑ k ∈ Finset.range (n + 1), w k * (A (k + 1) - A k)) -
      (∑ k ∈ Finset.range (n + 1), w k * (B (k + 1) - B k))| ≤
        eps * variationCost w n := by
  have he : (∑ k ∈ Finset.range (n + 1), w k * (A (k + 1) - A k)) -
      (∑ k ∈ Finset.range (n + 1), w k * (B (k + 1) - B k)) =
      ∑ k ∈ Finset.range (n + 1), w k *
        ((A (k + 1) - B (k + 1) - c) - (A k - B k - c)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  exact finite_abel_error w (fun k => A k - B k - c) n eps h

theorem cumulative_weighted_upper (w A B : ℕ → ℝ) (n : ℕ) (c eps : ℝ)
    (h : ∀ k ≤ n + 1, |A k - B k - c| ≤ eps) :
    (∑ k ∈ Finset.range (n + 1), w k * (A (k + 1) - A k)) ≤
      (∑ k ∈ Finset.range (n + 1), w k * (B (k + 1) - B k)) +
        eps * variationCost w n := by
  have hh := (abs_le.mp (cumulative_weighted_error w A B n c eps h)).2
  linarith

theorem variationCost_of_monotone (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ k ≤ n, 0 ≤ w k) (hm : ∀ k < n, w k ≤ w (k + 1)) :
    variationCost w n = 2 * w n := by
  have hs : (∑ k ∈ Finset.range n, |w (k + 1) - w k|) = w n - w 0 := by
    have he : (∑ k ∈ Finset.range n, |w (k + 1) - w k|) =
        ∑ k ∈ Finset.range n, (w (k + 1) - w k) :=
      Finset.sum_congr rfl (fun k hk => abs_of_nonneg (sub_nonneg.mpr (hm k (Finset.mem_range.mp hk))))
    rw [he]
    clear he hw hm
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [variationCost, hs, abs_of_nonneg (hw 0 (by omega)), abs_of_nonneg (hw n le_rfl)]
  ring

end
end TwinJacobsthal.Pass126
