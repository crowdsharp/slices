import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Discrete Abel summation with a total-variation error, without a
monotonicity assumption on the weights. There are n+1 bins and n+2 endpoints. -/
namespace Subcubic
namespace VariationAbel
open scoped BigOperators

noncomputable def boundaryVariation (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  |w 0| + |w n| + ∑ i ∈ Finset.range n, |w i - w (i+1)|

theorem boundaryVariation_nonneg (w : ℕ → ℝ) (n : ℕ) :
    0 ≤ boundaryVariation w n := by
  unfold boundaryVariation
  positivity

theorem summation_by_parts (w A : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), w i * (A (i+1) - A i)) =
      w n * A (n+1) - w 0 * A 0 +
        ∑ i ∈ Finset.range n, (w i - w (i+1)) * A (i+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

theorem weighted_increment_error (w A F : ℕ → ℝ) (C : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), w i * (A (i+1) - A i)) -
      (∑ i ∈ Finset.range (n+1), w i * (F (i+1) - F i)) =
      ∑ i ∈ Finset.range (n+1),
        w i * ((A (i+1)-F (i+1)-C) - (A i-F i-C)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_error_le_variation (w R : ℕ → ℝ) (n : ℕ) {E : ℝ}
    (herr : ∀ i ≤ n+1, |R i| ≤ E) :
    |∑ i ∈ Finset.range (n+1), w i * (R (i+1) - R i)| ≤
      E * boundaryVariation w n := by
  rw [summation_by_parts]
  have hsum : |∑ i ∈ Finset.range n, (w i-w (i+1))*R (i+1)| ≤
      ∑ i ∈ Finset.range n, E * |w i-w (i+1)| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, mul_comm E]
    exact mul_le_mul_of_nonneg_left (herr (i+1) (by have := Finset.mem_range.mp hi; omega))
      (abs_nonneg _)
  have hr : |w n * R (n+1)| ≤ E * |w n| := by
    rw [abs_mul, mul_comm E]
    exact mul_le_mul_of_nonneg_left (herr _ le_rfl) (abs_nonneg _)
  have hl : |w 0 * R 0| ≤ E * |w 0| := by
    rw [abs_mul, mul_comm E]
    exact mul_le_mul_of_nonneg_left (herr _ (Nat.zero_le _)) (abs_nonneg _)
  calc
    |w n * R (n+1) - w 0 * R 0 + ∑ i ∈ Finset.range n, (w i-w (i+1))*R (i+1)|
        ≤ |w n * R (n+1) - w 0 * R 0| +
            |∑ i ∈ Finset.range n, (w i-w (i+1))*R (i+1)| := abs_add _ _
    _ ≤ (|w n * R (n+1)| + |w 0 * R 0|) +
          ∑ i ∈ Finset.range n, E * |w i-w (i+1)| :=
        add_le_add (abs_sub _ _) hsum
    _ ≤ (E * |w n| + E * |w 0|) +
          ∑ i ∈ Finset.range n, E * |w i-w (i+1)| :=
        add_le_add_right (add_le_add hr hl) _
    _ = E * boundaryVariation w n := by
        rw [← Finset.mul_sum]
        unfold boundaryVariation
        ring

theorem weighted_difference_abs_le (w A F : ℕ → ℝ) (n : ℕ) {C E : ℝ}
    (herr : ∀ i ≤ n+1, |A i-F i-C| ≤ E) :
    |(∑ i ∈ Finset.range (n+1), w i * (A (i+1)-A i)) -
      (∑ i ∈ Finset.range (n+1), w i * (F (i+1)-F i))| ≤
        E * boundaryVariation w n := by
  rw [weighted_increment_error w A F C n]
  exact weighted_error_le_variation w (fun i => A i-F i-C) n herr

theorem weighted_bins_upper (w A F d : ℕ → ℝ) (n : ℕ) {C E : ℝ}
    (herr : ∀ i ≤ n+1, |A i-F i-C| ≤ E)
    (hw : ∀ i ≤ n, 0 ≤ w i)
    (hmain : ∀ i ≤ n, F (i+1)-F i ≤ d i) :
    (∑ i ∈ Finset.range (n+1), w i * (A (i+1)-A i)) ≤
      (∑ i ∈ Finset.range (n+1), w i * d i) + E * boundaryVariation w n := by
  have he := (le_abs_self _).trans (weighted_difference_abs_le w A F n herr)
  have hm : (∑ i ∈ Finset.range (n+1), w i * (F (i+1)-F i)) ≤
      ∑ i ∈ Finset.range (n+1), w i * d i := by
    apply Finset.sum_le_sum
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left (hmain i hin) (hw i hin)
  linarith

theorem boundaryVariation_of_nonneg (w : ℕ → ℝ) (n : ℕ)
    (hw0 : 0 ≤ w 0) (hwn : 0 ≤ w n) :
    boundaryVariation w n = w 0 + w n + ∑ i ∈ Finset.range n, |w i-w (i+1)| := by
  simp only [boundaryVariation, abs_of_nonneg hw0, abs_of_nonneg hwn]

theorem boundaryVariation_const (c : ℝ) (n : ℕ) :
    boundaryVariation (fun _ => c) n = 2 * |c| := by
  simp [boundaryVariation]
  ring

theorem boundaryVariation_oscillating_example :
    boundaryVariation (fun i => if i = 1 then (3 : ℝ) else 1) 2 = 6 := by
  norm_num [boundaryVariation, Finset.sum_range_succ]

theorem boundaryVariation_of_antitone (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i ≤ n, 0 ≤ w i) (hstep : ∀ i < n, w (i+1) ≤ w i) :
    boundaryVariation w n = 2 * w 0 := by
  rw [boundaryVariation_of_nonneg w n (hw 0 (Nat.zero_le _)) (hw n le_rfl)]
  have hs : (∑ i ∈ Finset.range n, |w i-w (i+1)|) =
      ∑ i ∈ Finset.range n, (w i-w (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact abs_of_nonneg (sub_nonneg.mpr (hstep i (Finset.mem_range.mp hi)))
  rw [hs, Finset.sum_range_sub']
  ring

theorem boundaryVariation_of_monotone (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i ≤ n, 0 ≤ w i) (hstep : ∀ i < n, w i ≤ w (i+1)) :
    boundaryVariation w n = 2 * w n := by
  rw [boundaryVariation_of_nonneg w n (hw 0 (Nat.zero_le _)) (hw n le_rfl)]
  have hs : (∑ i ∈ Finset.range n, |w i-w (i+1)|) =
      ∑ i ∈ Finset.range n, (w (i+1)-w i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_of_nonpos (sub_nonpos.mpr (hstep i (Finset.mem_range.mp hi)))]
    ring
  rw [hs, Finset.sum_range_sub]
  ring

end VariationAbel
end Subcubic
