module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b175-bell-berend-tassa-n14/ (exclude .lake/) -/


namespace SharpBounds

/-- Bell Berend–Tassa Scale ln(14/ln(15)) (n = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((14 : ℝ) / Real.log ((14 : ℝ) + 1))

theorem target_bound : target_pred (82141421 / 50000000) := by
  unfold target_pred
  rw [show (14:ℝ) + 1 = 15 by norm_num]
  have hlog15 : Real.log 15 = (3:ℝ)*Real.log 2 + Real.log (15/8:ℝ) := by
    calc Real.log 15 = Real.log ((2:ℝ)^3 * (15/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo15 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hlo15
  norm_num [Finset.sum_range_succ] at hlo15
  have hhi15 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hhi15
  norm_num [Finset.sum_range_succ] at hhi15
  have hlog7000000000 : Real.log 7000000000 = (32:ℝ)*Real.log 2 + Real.log (13671875/8388608:ℝ) := by
    calc Real.log 7000000000 = Real.log ((2:ℝ)^32 * (13671875/8388608:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo7000000000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (5283267/22060483:ℝ) by norm_num) (by norm_num : (5283267/22060483:ℝ) < 1) 12
  rw [show (1+(5283267/22060483:ℝ))/(1-(5283267/22060483:ℝ)) = (13671875/8388608:ℝ) by norm_num] at hlo7000000000
  norm_num [Finset.sum_range_succ] at hlo7000000000
  have hhi7000000000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (5283267/22060483:ℝ) by norm_num) (by norm_num : (5283267/22060483:ℝ) < 1) 12
  rw [show (1+(5283267/22060483:ℝ))/(1-(5283267/22060483:ℝ)) = (13671875/8388608:ℝ) by norm_num] at hhi7000000000
  norm_num [Finset.sum_range_succ] at hhi7000000000
  have hlog1354025101 : Real.log 1354025101 = (30:ℝ)*Real.log 2 + Real.log (1354025101/1073741824:ℝ) := by
    calc Real.log 1354025101 = Real.log ((2:ℝ)^30 * (1354025101/1073741824:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo1354025101 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (280283277/2427766925:ℝ) by norm_num) (by norm_num : (280283277/2427766925:ℝ) < 1) 12
  rw [show (1+(280283277/2427766925:ℝ))/(1-(280283277/2427766925:ℝ)) = (1354025101/1073741824:ℝ) by norm_num] at hlo1354025101
  norm_num [Finset.sum_range_succ] at hlo1354025101
  have hhi1354025101 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (280283277/2427766925:ℝ) by norm_num) (by norm_num : (280283277/2427766925:ℝ) < 1) 12
  rw [show (1+(280283277/2427766925:ℝ))/(1-(280283277/2427766925:ℝ)) = (1354025101/1073741824:ℝ) by norm_num] at hhi1354025101
  norm_num [Finset.sum_range_succ] at hhi1354025101
  have hlog : Real.log 15 ≤ (1354025101/500000000:ℝ) := by
    rw [hlog15]
    linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo15, hhi15, hlo7000000000, hhi7000000000, hlo1354025101, hhi1354025101]
  have hpos : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have hdiv : (14:ℝ) / (1354025101/500000000:ℝ) ≤ 14 / Real.log 15 :=
    div_le_div_of_nonneg_left (by norm_num) hpos hlog
  refine le_trans ?_ (Real.log_le_log (by norm_num) hdiv)
  rw [show (14:ℝ) / (1354025101/500000000:ℝ) = (7000000000:ℝ) / 1354025101 by norm_num,
    Real.log_div (by norm_num) (by norm_num), hlog7000000000, hlog1354025101]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo15, hhi15, hlo7000000000, hhi7000000000, hlo1354025101, hhi1354025101]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
