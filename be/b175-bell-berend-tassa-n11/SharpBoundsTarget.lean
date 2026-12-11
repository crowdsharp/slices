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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b175-bell-berend-tassa-n11/ (exclude .lake/) -/


namespace SharpBounds

/-- Bell Berend–Tassa Scale ln(11/ln(12)) (n = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((11 : ℝ) / Real.log ((11 : ℝ) + 1))

theorem target_bound : target_pred (743830081 / 500000000) := by
  unfold target_pred
  rw [show (11:ℝ) + 1 = 12 by norm_num]
  have hlog12 : Real.log 12 = (3:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
    calc Real.log 12 = Real.log ((2:ℝ)^3 * (3/2:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo12 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hlo12
  norm_num [Finset.sum_range_succ] at hlo12
  have hhi12 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hhi12
  norm_num [Finset.sum_range_succ] at hhi12
  have hlog11000000000 : Real.log 11000000000 = (33:ℝ)*Real.log 2 + Real.log (21484375/16777216:ℝ) := by
    calc Real.log 11000000000 = Real.log ((2:ℝ)^33 * (21484375/16777216:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo11000000000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (4707159/38261591:ℝ) by norm_num) (by norm_num : (4707159/38261591:ℝ) < 1) 12
  rw [show (1+(4707159/38261591:ℝ))/(1-(4707159/38261591:ℝ)) = (21484375/16777216:ℝ) by norm_num] at hlo11000000000
  norm_num [Finset.sum_range_succ] at hlo11000000000
  have hhi11000000000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (4707159/38261591:ℝ) by norm_num) (by norm_num : (4707159/38261591:ℝ) < 1) 12
  rw [show (1+(4707159/38261591:ℝ))/(1-(4707159/38261591:ℝ)) = (21484375/16777216:ℝ) by norm_num] at hhi11000000000
  norm_num [Finset.sum_range_succ] at hhi11000000000
  have hlog2484906651 : Real.log 2484906651 = (31:ℝ)*Real.log 2 + Real.log (2484906651/2147483648:ℝ) := by
    calc Real.log 2484906651 = Real.log ((2:ℝ)^31 * (2484906651/2147483648:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo2484906651 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (337423003/4632390299:ℝ) by norm_num) (by norm_num : (337423003/4632390299:ℝ) < 1) 12
  rw [show (1+(337423003/4632390299:ℝ))/(1-(337423003/4632390299:ℝ)) = (2484906651/2147483648:ℝ) by norm_num] at hlo2484906651
  norm_num [Finset.sum_range_succ] at hlo2484906651
  have hhi2484906651 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (337423003/4632390299:ℝ) by norm_num) (by norm_num : (337423003/4632390299:ℝ) < 1) 12
  rw [show (1+(337423003/4632390299:ℝ))/(1-(337423003/4632390299:ℝ)) = (2484906651/2147483648:ℝ) by norm_num] at hhi2484906651
  norm_num [Finset.sum_range_succ] at hhi2484906651
  have hlog : Real.log 12 ≤ (2484906651/1000000000:ℝ) := by
    rw [hlog12]
    linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo12, hhi12, hlo11000000000, hhi11000000000, hlo2484906651, hhi2484906651]
  have hpos : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hdiv : (11:ℝ) / (2484906651/1000000000:ℝ) ≤ 11 / Real.log 12 :=
    div_le_div_of_nonneg_left (by norm_num) hpos hlog
  refine le_trans ?_ (Real.log_le_log (by norm_num) hdiv)
  rw [show (11:ℝ) / (2484906651/1000000000:ℝ) = (11000000000:ℝ) / 2484906651 by norm_num,
    Real.log_div (by norm_num) (by norm_num), hlog11000000000, hlog2484906651]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo12, hhi12, hlo11000000000, hhi11000000000, hlo2484906651, hhi2484906651]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
