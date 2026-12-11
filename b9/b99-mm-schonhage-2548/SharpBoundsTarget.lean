module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mm/b99-mm-schonhage-2548/ (exclude .lake/) -/


namespace SharpBounds

/-- Schönhage (1981) Partial MM Exponent Threshold 2.548 ≤ C (≈ 2.5490) (Explicit matrix-multiplication tensor rank bound log_10(354)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Real.log (354 : ℝ) / Real.log (10 : ℝ) ≤ C

theorem target_bound : target_pred (13 / 5) := by
  unfold target_pred
  have hlog354 : Real.log 354 = (8:ℝ)*Real.log 2 + Real.log (177/128:ℝ) := by
    calc Real.log 354 = Real.log ((2:ℝ)^8 * (177/128:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo354 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (49/305:ℝ) by norm_num) (by norm_num : (49/305:ℝ) < 1) 12
  rw [show (1+(49/305:ℝ))/(1-(49/305:ℝ)) = (177/128:ℝ) by norm_num] at hlo354
  norm_num [Finset.sum_range_succ] at hlo354
  have hhi354 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (49/305:ℝ) by norm_num) (by norm_num : (49/305:ℝ) < 1) 12
  rw [show (1+(49/305:ℝ))/(1-(49/305:ℝ)) = (177/128:ℝ) by norm_num] at hhi354
  norm_num [Finset.sum_range_succ] at hhi354
  have hlog10 : Real.log 10 = (3:ℝ)*Real.log 2 + Real.log (5/4:ℝ) := by
    calc Real.log 10 = Real.log ((2:ℝ)^3 * (5/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo10 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hlo10
  norm_num [Finset.sum_range_succ] at hlo10
  have hhi10 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hhi10
  norm_num [Finset.sum_range_succ] at hhi10
  have h : 0 < Real.log 10 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ h).mpr
  rw [hlog354, hlog10]
  try simp only [Real.log_one,add_zero,zero_mul]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo354, hhi354, hlo10, hhi10]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
