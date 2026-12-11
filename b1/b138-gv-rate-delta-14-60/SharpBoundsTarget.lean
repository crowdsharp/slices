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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gv/b138-gv-rate-delta-14-60/ (exclude .lake/) -/


namespace SharpBounds

/-- Gilbert–Varshamov Asymptotic Rate 1 - H₂(14/60) ≥ C (≈ 0.2162) (Binary linear code existence rate at relative distance δ = 14/60 ≈ 0.233). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ 1 + ((14 : ℝ) / 60) * (Real.log ((14 : ℝ) / 60) / Real.log 2) +
    (((46 : ℝ) / 60) * (Real.log ((46 : ℝ) / 60) / Real.log 2))

theorem target_bound : target_pred (27 / 125) := by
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
  have hlog46 : Real.log 46 = (5:ℝ)*Real.log 2 + Real.log (23/16:ℝ) := by
    calc Real.log 46 = Real.log ((2:ℝ)^5 * (23/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo46 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (7/39:ℝ) by norm_num) (by norm_num : (7/39:ℝ) < 1) 12
  rw [show (1+(7/39:ℝ))/(1-(7/39:ℝ)) = (23/16:ℝ) by norm_num] at hlo46
  norm_num [Finset.sum_range_succ] at hlo46
  have hhi46 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (7/39:ℝ) by norm_num) (by norm_num : (7/39:ℝ) < 1) 12
  rw [show (1+(7/39:ℝ))/(1-(7/39:ℝ)) = (23/16:ℝ) by norm_num] at hhi46
  norm_num [Finset.sum_range_succ] at hhi46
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
  have he : 1 + ((14 : ℝ) / 60) * (Real.log ((14 : ℝ) / 60) / Real.log 2) + ((46 : ℝ) / 60) * (Real.log ((46 : ℝ) / 60) / Real.log 2) = (Real.log 2 + ((14 : ℝ) / 60) * (Real.log 14 - Real.log 60) +
     ((46 : ℝ) / 60) * (Real.log 46 - Real.log 60)) / Real.log 2 := by
    rw [Real.log_div (show (14 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num), Real.log_div (show (46 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num)] <;> field_simp [hpos.ne'] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog14, hlog46, hlog60]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo14, hhi14, hlo46, hhi46, hlo60, hhi60]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
