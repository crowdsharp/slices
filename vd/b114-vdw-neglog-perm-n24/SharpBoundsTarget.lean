import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(24!/24^{24}) ≤ C (≈ 21.49) (Logarithmic van der Waerden permanent bound at dimension n = 24). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (24 : ℝ) * Real.log (24 : ℝ) - Real.log (Nat.factorial 24 : ℝ) ≤ C

theorem target_bound : target_pred (2149/100) := by
  unfold target_pred
  have hlog24 : Real.log 24 = (4:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
    calc Real.log 24 = Real.log ((2:ℝ)^4 * (3/2:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hhi24 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 4
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hhi24
  norm_num [Finset.sum_range_succ] at hhi24
  have hlog620448401733239439360000 : Real.log 620448401733239439360000 = (79:ℝ)*Real.log 2 + Real.log (147926426347074375/144115188075855872:ℝ) := by
    calc Real.log 620448401733239439360000 = Real.log ((2:ℝ)^79 * (147926426347074375/144115188075855872:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo620448401733239439360000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3811238271218503/292041614422930247:ℝ) by norm_num) (by norm_num : (3811238271218503/292041614422930247:ℝ) < 1) 4
  rw [show (1+(3811238271218503/292041614422930247:ℝ))/(1-(3811238271218503/292041614422930247:ℝ)) = (147926426347074375/144115188075855872:ℝ) by norm_num] at hlo620448401733239439360000
  norm_num [Finset.sum_range_succ] at hlo620448401733239439360000
  rw [show (Nat.factorial 24 : ℝ) = 620448401733239439360000 by norm_num [Nat.factorial]]
  rw [hlog24, hlog620448401733239439360000]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hhi24, hlo620448401733239439360000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
