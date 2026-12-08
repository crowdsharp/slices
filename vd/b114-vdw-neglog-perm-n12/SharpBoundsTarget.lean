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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n12/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(12!/12^{12}) ≤ C (≈ 9.83) (Logarithmic van der Waerden permanent bound at dimension n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (12 : ℝ) * Real.log (12 : ℝ) - Real.log (Nat.factorial 12 : ℝ) ≤ C

theorem target_bound : target_pred (246 / 25) := by
  unfold target_pred
  have hlog12 : Real.log 12 = (3:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
    calc Real.log 12 = Real.log ((2:ℝ)^3 * (3/2:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo12 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hlo12
  norm_num [Finset.sum_range_succ] at hlo12
  have hhi12 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hhi12
  norm_num [Finset.sum_range_succ] at hhi12
  have hlog479001600 : Real.log 479001600 = (28:ℝ)*Real.log 2 + Real.log (467775/262144:ℝ) := by
    calc Real.log 479001600 = Real.log ((2:ℝ)^28 * (467775/262144:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo479001600 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (205631/729919:ℝ) by norm_num) (by norm_num : (205631/729919:ℝ) < 1) 12
  rw [show (1+(205631/729919:ℝ))/(1-(205631/729919:ℝ)) = (467775/262144:ℝ) by norm_num] at hlo479001600
  norm_num [Finset.sum_range_succ] at hlo479001600
  have hhi479001600 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (205631/729919:ℝ) by norm_num) (by norm_num : (205631/729919:ℝ) < 1) 12
  rw [show (1+(205631/729919:ℝ))/(1-(205631/729919:ℝ)) = (467775/262144:ℝ) by norm_num] at hhi479001600
  norm_num [Finset.sum_range_succ] at hhi479001600
  rw [show (Nat.factorial 12 : ℝ) = 479001600 by norm_num [Nat.factorial]]
  rw [hlog12, hlog479001600]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo12, hhi12, hlo479001600, hhi479001600]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
