import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Chebyshev Second Function ψ(11) = log(lcm(1..11)) ≥ C (≈ 10.2299) (Exact Chebyshev ψ(11) ≈ 10.22991). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 11).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (10229/1000) := by
  have h : (Finset.Icc (1 : ℕ) 11).lcm id = 27720 := rfl
  have hc : (((Finset.Icc (1 : ℕ) 11).lcm id : ℕ) : ℝ) = 27720 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog27720 : Real.log 27720 = (14:ℝ)*Real.log 2 + Real.log (3465/2048:ℝ) := by
    calc Real.log 27720 = Real.log ((2:ℝ)^14 * (3465/2048:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo27720 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1417/5513:ℝ) by norm_num) (by norm_num : (1417/5513:ℝ) < 1) 4
  rw [show (1+(1417/5513:ℝ))/(1-(1417/5513:ℝ)) = (3465/2048:ℝ) by norm_num] at hlo27720
  norm_num [Finset.sum_range_succ] at hlo27720
  rw [hlog27720]
  linarith only [Real.log_two_gt_d9, hlo27720]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
