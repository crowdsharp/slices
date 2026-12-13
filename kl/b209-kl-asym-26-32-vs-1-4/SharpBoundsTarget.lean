import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Asymmetric Chernoff KL D_KL(26/32 ‖ 1/4) (p = 26/32, q = 1/4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (26 : ℝ) / 32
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

private theorem logA : (294663749/250000000 : ℝ) ≤ Real.log (13/4 : ℝ) := by
  apply logLower _ (5/21 : ℝ) _ 1
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logB : (-108304247/78125000 : ℝ) ≤ Real.log (1/4 : ℝ) := by
  have h : Real.log (4/1 : ℝ) ≤ (108304247/78125000 : ℝ) := by
    apply logUpper _ (0/1 : ℝ) _ 2
    all_goals norm_num [expansion, Finset.sum_range_succ]
  rw [show (1/4 : ℝ) = ((4/1 : ℝ))⁻¹ by norm_num, Real.log_inv]
  linarith only [h]

private theorem klLower :
    (3488634957/5000000000 : ℝ) ≤ ((26 : ℝ) / 32) * Real.log (4 * ((26 : ℝ) / 32)) +
        (1 - (26 : ℝ) / 32) * Real.log ((4 / 3 : ℝ) * (1 - (26 : ℝ) / 32)) := by
  rw [show (4 : ℝ) * ((26 : ℝ) / 32) = (13/4 : ℝ) by norm_num,
    show (4 / 3 : ℝ) * (1 - (26 : ℝ) / 32) = (1/4 : ℝ) by norm_num]
  linarith only [logA, logB]

theorem target_bound : target_pred (3488634957/5000000000 : ℝ) := klLower

end SharpBounds

#print axioms SharpBounds.target_bound
