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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gv/b138-gv-rate-delta-6-60/ (exclude .lake/) -/


namespace SharpBounds

/-- Gilbert–Varshamov Asymptotic Rate 1 - H₂(6/60) ≥ C (≈ 0.5310) (Binary linear code existence rate at relative distance δ = 6/60 ≈ 0.100). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ 1 + ((6 : ℝ) / 60) * (Real.log ((6 : ℝ) / 60) / Real.log 2) +
    (((54 : ℝ) / 60) * (Real.log ((54 : ℝ) / 60) / Real.log 2))

theorem target_bound : target_pred (531 / 1000) := by
  unfold target_pred
  have hlog6 : Real.log 6 = (2:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
    calc Real.log 6 = Real.log ((2:ℝ)^2 * (3/2:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo6 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hlo6
  norm_num [Finset.sum_range_succ] at hlo6
  have hhi6 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hhi6
  norm_num [Finset.sum_range_succ] at hhi6
  have hlog54 : Real.log 54 = (5:ℝ)*Real.log 2 + Real.log (27/16:ℝ) := by
    calc Real.log 54 = Real.log ((2:ℝ)^5 * (27/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo54 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (11/43:ℝ) by norm_num) (by norm_num : (11/43:ℝ) < 1) 12
  rw [show (1+(11/43:ℝ))/(1-(11/43:ℝ)) = (27/16:ℝ) by norm_num] at hlo54
  norm_num [Finset.sum_range_succ] at hlo54
  have hhi54 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (11/43:ℝ) by norm_num) (by norm_num : (11/43:ℝ) < 1) 12
  rw [show (1+(11/43:ℝ))/(1-(11/43:ℝ)) = (27/16:ℝ) by norm_num] at hhi54
  norm_num [Finset.sum_range_succ] at hhi54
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
  have he : 1 + ((6 : ℝ) / 60) * (Real.log ((6 : ℝ) / 60) / Real.log 2) + ((54 : ℝ) / 60) * (Real.log ((54 : ℝ) / 60) / Real.log 2) = (Real.log 2 + ((6 : ℝ) / 60) * (Real.log 6 - Real.log 60) +
     ((54 : ℝ) / 60) * (Real.log 54 - Real.log 60)) / Real.log 2 := by
    rw [Real.log_div (show (6 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num), Real.log_div (show (54 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num)] <;> field_simp [hpos.ne'] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog6, hlog54, hlog60]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo6, hhi6, hlo54, hhi54, hlo60, hhi60]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
