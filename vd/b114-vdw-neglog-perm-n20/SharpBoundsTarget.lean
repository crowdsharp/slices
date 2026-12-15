import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(20!/20^{20}) ≤ C (≈ 17.58) (Logarithmic van der Waerden permanent bound at dimension n = 20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (20 : ℝ) * Real.log (20 : ℝ) - Real.log (Nat.factorial 20 : ℝ) ≤ C

theorem target_bound : target_pred (1758/100) := by
  unfold target_pred
  have hlog20 : Real.log 20 = (4:ℝ)*Real.log 2 + Real.log (5/4:ℝ) := by
    calc Real.log 20 = Real.log ((2:ℝ)^4 * (5/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hhi20 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 4
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hhi20
  norm_num [Finset.sum_range_succ] at hhi20
  have hlog2432902008176640000 : Real.log 2432902008176640000 = (61:ℝ)*Real.log 2 + Real.log (9280784638125/8796093022208:ℝ) := by
    calc Real.log 2432902008176640000 = Real.log ((2:ℝ)^61 * (9280784638125/8796093022208:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo2432902008176640000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (484691615917/18076877660333:ℝ) by norm_num) (by norm_num : (484691615917/18076877660333:ℝ) < 1) 4
  rw [show (1+(484691615917/18076877660333:ℝ))/(1-(484691615917/18076877660333:ℝ)) = (9280784638125/8796093022208:ℝ) by norm_num] at hlo2432902008176640000
  norm_num [Finset.sum_range_succ] at hlo2432902008176640000
  rw [show (Nat.factorial 20 : ℝ) = 2432902008176640000 by norm_num [Nat.factorial]]
  rw [hlog20, hlog2432902008176640000]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hhi20, hlo2432902008176640000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
