import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(21!/21^{21}) ≤ C (≈ 18.55) (Logarithmic van der Waerden permanent bound at dimension n = 21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (21 : ℝ) * Real.log (21 : ℝ) - Real.log (Nat.factorial 21 : ℝ) ≤ C

theorem target_bound : target_pred (1856/100) := by
  unfold target_pred
  have hlog21 : Real.log 21 = (4:ℝ)*Real.log 2 + Real.log (21/16:ℝ) := by
    calc Real.log 21 = Real.log ((2:ℝ)^4 * (21/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hhi21 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (5/37:ℝ) by norm_num) (by norm_num : (5/37:ℝ) < 1) 4
  rw [show (1+(5/37:ℝ))/(1-(5/37:ℝ)) = (21/16:ℝ) by norm_num] at hhi21
  norm_num [Finset.sum_range_succ] at hhi21
  have hlog51090942171709440000 : Real.log 51090942171709440000 = (65:ℝ)*Real.log 2 + Real.log (194896477400625/140737488355328:ℝ) := by
    calc Real.log 51090942171709440000 = Real.log ((2:ℝ)^65 * (194896477400625/140737488355328:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo51090942171709440000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (54158989045297/335633965755953:ℝ) by norm_num) (by norm_num : (54158989045297/335633965755953:ℝ) < 1) 4
  rw [show (1+(54158989045297/335633965755953:ℝ))/(1-(54158989045297/335633965755953:ℝ)) = (194896477400625/140737488355328:ℝ) by norm_num] at hlo51090942171709440000
  norm_num [Finset.sum_range_succ] at hlo51090942171709440000
  rw [show (Nat.factorial 21 : ℝ) = 51090942171709440000 by norm_num [Nat.factorial]]
  rw [hlog21, hlog51090942171709440000]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hhi21, hlo51090942171709440000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
