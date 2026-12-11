module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gv/b138-gv-rate-delta-19-60/ (exclude .lake/) -/


namespace SharpBounds

/-- Gilbert–Varshamov Asymptotic Rate 1 - H₂(19/60) ≥ C (≈ 0.0993) (Binary linear code existence rate at relative distance δ = 19/60 ≈ 0.317). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ 1 + ((19 : ℝ) / 60) * (Real.log ((19 : ℝ) / 60) / Real.log 2) +
    (((41 : ℝ) / 60) * (Real.log ((41 : ℝ) / 60) / Real.log 2))

theorem target_bound : target_pred (99 / 1000) := by
  unfold target_pred
  have hlog19 : Real.log 19 = (4:ℝ)*Real.log 2 + Real.log (19/16:ℝ) := by
    calc Real.log 19 = Real.log ((2:ℝ)^4 * (19/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo19 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/35:ℝ) by norm_num) (by norm_num : (3/35:ℝ) < 1) 12
  rw [show (1+(3/35:ℝ))/(1-(3/35:ℝ)) = (19/16:ℝ) by norm_num] at hlo19
  norm_num [Finset.sum_range_succ] at hlo19
  have hhi19 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/35:ℝ) by norm_num) (by norm_num : (3/35:ℝ) < 1) 12
  rw [show (1+(3/35:ℝ))/(1-(3/35:ℝ)) = (19/16:ℝ) by norm_num] at hhi19
  norm_num [Finset.sum_range_succ] at hhi19
  have hlog41 : Real.log 41 = (5:ℝ)*Real.log 2 + Real.log (41/32:ℝ) := by
    calc Real.log 41 = Real.log ((2:ℝ)^5 * (41/32:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo41 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (9/73:ℝ) by norm_num) (by norm_num : (9/73:ℝ) < 1) 12
  rw [show (1+(9/73:ℝ))/(1-(9/73:ℝ)) = (41/32:ℝ) by norm_num] at hlo41
  norm_num [Finset.sum_range_succ] at hlo41
  have hhi41 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (9/73:ℝ) by norm_num) (by norm_num : (9/73:ℝ) < 1) 12
  rw [show (1+(9/73:ℝ))/(1-(9/73:ℝ)) = (41/32:ℝ) by norm_num] at hhi41
  norm_num [Finset.sum_range_succ] at hhi41
  have hlog60 : Real.log 60 = (5:ℝ)*Real.log 2 + Real.log (15/8:ℝ) := by
    calc Real.log 60 = Real.log ((2:ℝ)^5 * (15/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo60 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hlo60
  norm_num [Finset.sum_range_succ] at hlo60
  have hhi60 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hhi60
  norm_num [Finset.sum_range_succ] at hhi60
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 1 + ((19 : ℝ) / 60) * (Real.log ((19 : ℝ) / 60) / Real.log 2) + ((41 : ℝ) / 60) * (Real.log ((41 : ℝ) / 60) / Real.log 2) = (Real.log 2 + ((19 : ℝ) / 60) * (Real.log 19 - Real.log 60) +
     ((41 : ℝ) / 60) * (Real.log 41 - Real.log 60)) / Real.log 2 := by
    rw [Real.log_div (show (19 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num), Real.log_div (show (41 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num)] <;> field_simp [hpos.ne'] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog19, hlog41, hlog60]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo19, hhi19, hlo41, hhi41, hlo60, hhi60]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
