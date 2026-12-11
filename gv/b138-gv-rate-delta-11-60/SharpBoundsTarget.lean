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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gv/b138-gv-rate-delta-11-60/ (exclude .lake/) -/


namespace SharpBounds

/-- Gilbert–Varshamov Asymptotic Rate 1 - H₂(11/60) ≥ C (≈ 0.3127) (Binary linear code existence rate at relative distance δ = 11/60 ≈ 0.183). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ 1 + ((11 : ℝ) / 60) * (Real.log ((11 : ℝ) / 60) / Real.log 2) +
    (((49 : ℝ) / 60) * (Real.log ((49 : ℝ) / 60) / Real.log 2))

theorem target_bound : target_pred (39 / 125) := by
  unfold target_pred
  have hlog11 : Real.log 11 = (3:ℝ)*Real.log 2 + Real.log (11/8:ℝ) := by
    calc Real.log 11 = Real.log ((2:ℝ)^3 * (11/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo11 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/19:ℝ) by norm_num) (by norm_num : (3/19:ℝ) < 1) 12
  rw [show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at hlo11
  norm_num [Finset.sum_range_succ] at hlo11
  have hhi11 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/19:ℝ) by norm_num) (by norm_num : (3/19:ℝ) < 1) 12
  rw [show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at hhi11
  norm_num [Finset.sum_range_succ] at hhi11
  have hlog49 : Real.log 49 = (5:ℝ)*Real.log 2 + Real.log (49/32:ℝ) := by
    calc Real.log 49 = Real.log ((2:ℝ)^5 * (49/32:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo49 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (17/81:ℝ) by norm_num) (by norm_num : (17/81:ℝ) < 1) 12
  rw [show (1+(17/81:ℝ))/(1-(17/81:ℝ)) = (49/32:ℝ) by norm_num] at hlo49
  norm_num [Finset.sum_range_succ] at hlo49
  have hhi49 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (17/81:ℝ) by norm_num) (by norm_num : (17/81:ℝ) < 1) 12
  rw [show (1+(17/81:ℝ))/(1-(17/81:ℝ)) = (49/32:ℝ) by norm_num] at hhi49
  norm_num [Finset.sum_range_succ] at hhi49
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
  have he : 1 + ((11 : ℝ) / 60) * (Real.log ((11 : ℝ) / 60) / Real.log 2) + ((49 : ℝ) / 60) * (Real.log ((49 : ℝ) / 60) / Real.log 2) = (Real.log 2 + ((11 : ℝ) / 60) * (Real.log 11 - Real.log 60) +
     ((49 : ℝ) / 60) * (Real.log 49 - Real.log 60)) / Real.log 2 := by
    rw [Real.log_div (show (11 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num), Real.log_div (show (49 : ℝ) ≠ 0 by norm_num) (show (60 : ℝ) ≠ 0 by norm_num)] <;> field_simp [hpos.ne'] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog11, hlog49, hlog60]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo11, hhi11, hlo49, hhi49, hlo60, hhi60]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
