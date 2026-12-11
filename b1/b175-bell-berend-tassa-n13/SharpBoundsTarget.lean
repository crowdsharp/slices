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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b175-bell-berend-tassa-n13/ (exclude .lake/) -/


namespace SharpBounds

/-- Bell Berend–Tassa Scale ln(13/ln(14)) (n = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((13 : ℝ) / Real.log ((13 : ℝ) + 1))

theorem target_bound : target_pred (1594527559 / 1000000000) := by
  unfold target_pred
  rw [show (13:ℝ) + 1 = 14 by norm_num]
  have hlog14 : Real.log 14 = (3:ℝ)*Real.log 2 + Real.log (7/4:ℝ) := by
    calc Real.log 14 = Real.log ((2:ℝ)^3 * (7/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo14 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hlo14
  norm_num [Finset.sum_range_succ] at hlo14
  have hhi14 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hhi14
  norm_num [Finset.sum_range_succ] at hhi14
  have hlog13000000000 : Real.log 13000000000 = (33:ℝ)*Real.log 2 + Real.log (25390625/16777216:ℝ) := by
    calc Real.log 13000000000 = Real.log ((2:ℝ)^33 * (25390625/16777216:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo13000000000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (8613409/42167841:ℝ) by norm_num) (by norm_num : (8613409/42167841:ℝ) < 1) 12
  rw [show (1+(8613409/42167841:ℝ))/(1-(8613409/42167841:ℝ)) = (25390625/16777216:ℝ) by norm_num] at hlo13000000000
  norm_num [Finset.sum_range_succ] at hlo13000000000
  have hhi13000000000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (8613409/42167841:ℝ) by norm_num) (by norm_num : (8613409/42167841:ℝ) < 1) 12
  rw [show (1+(8613409/42167841:ℝ))/(1-(8613409/42167841:ℝ)) = (25390625/16777216:ℝ) by norm_num] at hhi13000000000
  norm_num [Finset.sum_range_succ] at hhi13000000000
  have hlog2639057331 : Real.log 2639057331 = (31:ℝ)*Real.log 2 + Real.log (2639057331/2147483648:ℝ) := by
    calc Real.log 2639057331 = Real.log ((2:ℝ)^31 * (2639057331/2147483648:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo2639057331 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (491573683/4786540979:ℝ) by norm_num) (by norm_num : (491573683/4786540979:ℝ) < 1) 12
  rw [show (1+(491573683/4786540979:ℝ))/(1-(491573683/4786540979:ℝ)) = (2639057331/2147483648:ℝ) by norm_num] at hlo2639057331
  norm_num [Finset.sum_range_succ] at hlo2639057331
  have hhi2639057331 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (491573683/4786540979:ℝ) by norm_num) (by norm_num : (491573683/4786540979:ℝ) < 1) 12
  rw [show (1+(491573683/4786540979:ℝ))/(1-(491573683/4786540979:ℝ)) = (2639057331/2147483648:ℝ) by norm_num] at hhi2639057331
  norm_num [Finset.sum_range_succ] at hhi2639057331
  have hlog : Real.log 14 ≤ (2639057331/1000000000:ℝ) := by
    rw [hlog14]
    linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo14, hhi14, hlo13000000000, hhi13000000000, hlo2639057331, hhi2639057331]
  have hpos : 0 < Real.log 14 := Real.log_pos (by norm_num)
  have hdiv : (13:ℝ) / (2639057331/1000000000:ℝ) ≤ 13 / Real.log 14 :=
    div_le_div_of_nonneg_left (by norm_num) hpos hlog
  refine le_trans ?_ (Real.log_le_log (by norm_num) hdiv)
  rw [show (13:ℝ) / (2639057331/1000000000:ℝ) = (13000000000:ℝ) / 2639057331 by norm_num,
    Real.log_div (by norm_num) (by norm_num), hlog13000000000, hlog2639057331]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo14, hhi14, hlo13000000000, hhi13000000000, hlo2639057331, hhi2639057331]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
