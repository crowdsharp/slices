import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(18!/18^{18}) ≤ C (≈ 15.63) (Logarithmic van der Waerden permanent bound at dimension n = 18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (18 : ℝ) * Real.log (18 : ℝ) - Real.log (Nat.factorial 18 : ℝ) ≤ C

theorem target_bound : target_pred (391/25) := by
  unfold target_pred
  have hlog18 : Real.log 18 = (4:ℝ)*Real.log 2 + Real.log (9/8:ℝ) := by
    calc Real.log 18 = Real.log ((2:ℝ)^4 * (9/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hhi18 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/17:ℝ) by norm_num) (by norm_num : (1/17:ℝ) < 1) 4
  rw [show (1+(1/17:ℝ))/(1-(1/17:ℝ)) = (9/8:ℝ) by norm_num] at hhi18
  norm_num [Finset.sum_range_succ] at hhi18
  have hlog6402373705728000 : Real.log 6402373705728000 = (52:ℝ)*Real.log 2 + Real.log (97692469875/68719476736:ℝ) := by
    calc Real.log 6402373705728000 = Real.log ((2:ℝ)^52 * (97692469875/68719476736:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo6402373705728000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (28972993139/166411946611:ℝ) by norm_num) (by norm_num : (28972993139/166411946611:ℝ) < 1) 4
  rw [show (1+(28972993139/166411946611:ℝ))/(1-(28972993139/166411946611:ℝ)) = (97692469875/68719476736:ℝ) by norm_num] at hlo6402373705728000
  norm_num [Finset.sum_range_succ] at hlo6402373705728000
  rw [show (Nat.factorial 18 : ℝ) = 6402373705728000 by norm_num [Nat.factorial]]
  rw [hlog18, hlog6402373705728000]
  linarith only [Real.log_two_lt_d9, hhi18, hlo6402373705728000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
