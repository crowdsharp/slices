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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n14/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(14!/14^{14}) ≤ C (≈ 11.76) (Logarithmic van der Waerden permanent bound at dimension n = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (14 : ℝ) * Real.log (14 : ℝ) - Real.log (Nat.factorial 14 : ℝ) ≤ C

theorem target_bound : target_pred (294 / 25) := by
  unfold target_pred
  have hlog14 : Real.log 14 = (3:ℝ)*Real.log 2 + Real.log (7/4:ℝ) := by
    calc Real.log 14 = Real.log ((2:ℝ)^3 * (7/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo14 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hlo14
  norm_num [Finset.sum_range_succ] at hlo14
  have hhi14 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hhi14
  norm_num [Finset.sum_range_succ] at hhi14
  have hlog87178291200 : Real.log 87178291200 = (36:ℝ)*Real.log 2 + Real.log (42567525/33554432:ℝ) := by
    calc Real.log 87178291200 = Real.log ((2:ℝ)^36 * (42567525/33554432:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo87178291200 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (9013093/76121957:ℝ) by norm_num) (by norm_num : (9013093/76121957:ℝ) < 1) 12
  rw [show (1+(9013093/76121957:ℝ))/(1-(9013093/76121957:ℝ)) = (42567525/33554432:ℝ) by norm_num] at hlo87178291200
  norm_num [Finset.sum_range_succ] at hlo87178291200
  have hhi87178291200 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (9013093/76121957:ℝ) by norm_num) (by norm_num : (9013093/76121957:ℝ) < 1) 12
  rw [show (1+(9013093/76121957:ℝ))/(1-(9013093/76121957:ℝ)) = (42567525/33554432:ℝ) by norm_num] at hhi87178291200
  norm_num [Finset.sum_range_succ] at hhi87178291200
  rw [show (Nat.factorial 14 : ℝ) = 87178291200 by norm_num [Nat.factorial]]
  rw [hlog14, hlog87178291200]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo14, hhi14, hlo87178291200, hhi87178291200]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
