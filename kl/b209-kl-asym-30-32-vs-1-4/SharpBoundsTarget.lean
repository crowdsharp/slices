import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Asymmetric Chernoff KL D_KL(30/32 ‖ 1/4) (p = 30/32, q = 1/4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (30 : ℝ) / 32
  C ≤ p * Real.log (4 * p) + (1 - p) * Real.log ((4 / 3 : ℝ) * (1 - p))

end SharpBounds

namespace SharpBounds

private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)

private theorem logLower (z t L : ℝ) (j : ℕ) (ht : 0 ≤ t) (ht' : t < 1)
    (hz : (2 : ℝ)^j * ((1+t)/(1-t)) = z)
    (hn : L ≤ j * (0.6931471803 : ℝ) + 2 * expansion t) :
    L ≤ Real.log z := by
  rw [← hz, Real.log_mul (by positivity) (div_pos (by linarith) (by linarith)).ne',
    Real.log_pow]
  have h := Real.sum_range_le_log_div ht ht' 10
  push_cast at h
  have hj := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  unfold expansion at hn
  linarith only [h, hj, hn]

private theorem logUpper (z t U : ℝ) (j : ℕ) (ht : 0 ≤ t) (ht' : t < 1)
    (hz : (2 : ℝ)^j * ((1+t)/(1-t)) = z)
    (hn : j * (0.6931471808 : ℝ) + 2 * (expansion t + t^21/(1-t^2)) ≤ U) :
    Real.log z ≤ U := by
  rw [← hz, Real.log_mul (by positivity) (div_pos (by linarith) (by linarith)).ne',
    Real.log_pow]
  have h := Real.log_div_le_sum_range_add ht ht' 10
  push_cast at h
  norm_num at h
  have hj := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  unfold expansion at hn
  linarith only [h, hj, hn]

private theorem logA : (13217558397/10000000000 : ℝ) ≤ Real.log (15/4 : ℝ) := by
  apply logLower _ (7/23 : ℝ) _ 1
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logB : (-12424533253/5000000000 : ℝ) ≤ Real.log (1/12 : ℝ) := by
  have h : Real.log (12/1 : ℝ) ≤ (12424533253/5000000000 : ℝ) := by
    apply logUpper _ (1/5 : ℝ) _ 3
    all_goals norm_num [expansion, Finset.sum_range_succ]
  rw [show (1/12 : ℝ) = ((12/1 : ℝ))⁻¹ by norm_num, Real.log_inv]
  linarith only [h]

private theorem klLower :
    (541919717/500000000 : ℝ) ≤ ((30 : ℝ) / 32) * Real.log (4 * ((30 : ℝ) / 32)) +
        (1 - (30 : ℝ) / 32) * Real.log ((4 / 3 : ℝ) * (1 - (30 : ℝ) / 32)) := by
  rw [show (4 : ℝ) * ((30 : ℝ) / 32) = (15/4 : ℝ) by norm_num,
    show (4 / 3 : ℝ) * (1 - (30 : ℝ) / 32) = (1/12 : ℝ) by norm_num]
  linarith only [logA, logB]

theorem target_bound : target_pred (541919717/500000000 : ℝ) := klLower

end SharpBounds

#print axioms SharpBounds.target_bound
