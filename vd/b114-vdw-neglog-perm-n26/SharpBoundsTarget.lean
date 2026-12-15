import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(26!/26^{26}) ≤ C (≈ 23.45) (Logarithmic van der Waerden permanent bound at dimension n = 26). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (26 : ℝ) * Real.log (26 : ℝ) - Real.log (Nat.factorial 26 : ℝ) ≤ C

theorem target_bound : target_pred (2345/100) := by
  unfold target_pred
  have hlog26 : Real.log 26 = (4:ℝ)*Real.log 2 + Real.log (13/8:ℝ) := by
    calc Real.log 26 = Real.log ((2:ℝ)^4 * (13/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hhi26 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 4
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hhi26
  norm_num [Finset.sum_range_succ] at hhi26
  have hlog403291461126605635584000000 : Real.log 403291461126605635584000000 = (88:ℝ)*Real.log 2 + Real.log (48076088562799171875/36893488147419103232:ℝ) := by
    calc Real.log 403291461126605635584000000 = Real.log ((2:ℝ)^88 * (48076088562799171875/36893488147419103232:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo403291461126605635584000000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (11182600415380068643/84969576710218275107:ℝ) by norm_num) (by norm_num : (11182600415380068643/84969576710218275107:ℝ) < 1) 4
  rw [show (1+(11182600415380068643/84969576710218275107:ℝ))/(1-(11182600415380068643/84969576710218275107:ℝ)) = (48076088562799171875/36893488147419103232:ℝ) by norm_num] at hlo403291461126605635584000000
  norm_num [Finset.sum_range_succ] at hlo403291461126605635584000000
  rw [show (Nat.factorial 26 : ℝ) = 403291461126605635584000000 by norm_num [Nat.factorial]]
  rw [hlog26, hlog403291461126605635584000000]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hhi26, hlo403291461126605635584000000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
