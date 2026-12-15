import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Bini (1979) 12×12 Border-Rank Exponent log₁₂(1000) ≤ C (≈ 2.7799) (Explicit matrix-multiplication tensor rank bound log_12(1000)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Real.log (1000 : ℝ) / Real.log (12 : ℝ) ≤ C

theorem target_bound : target_pred (139/50) := by
  unfold target_pred
  have hlog1000 : Real.log 1000 = (9:ℝ)*Real.log 2 + Real.log (125/64:ℝ) := by
    calc Real.log 1000 = Real.log ((2:ℝ)^9 * (125/64:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hhi1000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (61/189:ℝ) by norm_num) (by norm_num : (61/189:ℝ) < 1) 5
  rw [show (1+(61/189:ℝ))/(1-(61/189:ℝ)) = (125/64:ℝ) by norm_num] at hhi1000
  norm_num [Finset.sum_range_succ] at hhi1000
  have hlog12 : Real.log 12 = (3:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
    calc Real.log 12 = Real.log ((2:ℝ)^3 * (3/2:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo12 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 5
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hlo12
  norm_num [Finset.sum_range_succ] at hlo12
  have h : 0 < Real.log 12 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ h).mpr
  rw [hlog1000, hlog12]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hhi1000, hlo12]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
