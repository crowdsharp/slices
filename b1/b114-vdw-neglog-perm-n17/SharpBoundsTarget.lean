module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n17/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(17!/17^{17}) ≤ C (≈ 14.66) (Logarithmic van der Waerden permanent bound at dimension n = 17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (17 : ℝ) * Real.log (17 : ℝ) - Real.log (Nat.factorial 17 : ℝ) ≤ C

theorem target_bound : target_pred (733 / 50) := by
  unfold target_pred
  have hlog17 : Real.log 17 = (4:ℝ)*Real.log 2 + Real.log (17/16:ℝ) := by
    calc Real.log 17 = Real.log ((2:ℝ)^4 * (17/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo17 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/33:ℝ) by norm_num) (by norm_num : (1/33:ℝ) < 1) 12
  rw [show (1+(1/33:ℝ))/(1-(1/33:ℝ)) = (17/16:ℝ) by norm_num] at hlo17
  norm_num [Finset.sum_range_succ] at hlo17
  have hhi17 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/33:ℝ) by norm_num) (by norm_num : (1/33:ℝ) < 1) 12
  rw [show (1+(1/33:ℝ))/(1-(1/33:ℝ)) = (17/16:ℝ) by norm_num] at hhi17
  norm_num [Finset.sum_range_succ] at hhi17
  have hlog355687428096000 : Real.log 355687428096000 = (48:ℝ)*Real.log 2 + Real.log (10854718875/8589934592:ℝ) := by
    calc Real.log 355687428096000 = Real.log ((2:ℝ)^48 * (10854718875/8589934592:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo355687428096000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (2264784283/19444653467:ℝ) by norm_num) (by norm_num : (2264784283/19444653467:ℝ) < 1) 12
  rw [show (1+(2264784283/19444653467:ℝ))/(1-(2264784283/19444653467:ℝ)) = (10854718875/8589934592:ℝ) by norm_num] at hlo355687428096000
  norm_num [Finset.sum_range_succ] at hlo355687428096000
  have hhi355687428096000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (2264784283/19444653467:ℝ) by norm_num) (by norm_num : (2264784283/19444653467:ℝ) < 1) 12
  rw [show (1+(2264784283/19444653467:ℝ))/(1-(2264784283/19444653467:ℝ)) = (10854718875/8589934592:ℝ) by norm_num] at hhi355687428096000
  norm_num [Finset.sum_range_succ] at hhi355687428096000
  rw [show (Nat.factorial 17 : ℝ) = 355687428096000 by norm_num [Nat.factorial]]
  rw [hlog17, hlog355687428096000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo17, hhi17, hlo355687428096000, hhi355687428096000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
