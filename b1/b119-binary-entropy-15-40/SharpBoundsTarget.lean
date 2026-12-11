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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-15-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(15/40) ≥ C (≈ 0.9544 bits) (Exact Shannon binary entropy at p = 15/40 = 0.375). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((15 : ℝ) / 40) * (Real.log ((15 : ℝ) / 40) / Real.log 2) +
    (((25 : ℝ) / 40) * (Real.log ((25 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (477 / 500) := by
  unfold target_pred
  have hlog15 : Real.log 15 = (3:ℝ)*Real.log 2 + Real.log (15/8:ℝ) := by
    calc Real.log 15 = Real.log ((2:ℝ)^3 * (15/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo15 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hlo15
  norm_num [Finset.sum_range_succ] at hlo15
  have hhi15 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hhi15
  norm_num [Finset.sum_range_succ] at hhi15
  have hlog25 : Real.log 25 = (4:ℝ)*Real.log 2 + Real.log (25/16:ℝ) := by
    calc Real.log 25 = Real.log ((2:ℝ)^4 * (25/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo25 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (9/41:ℝ) by norm_num) (by norm_num : (9/41:ℝ) < 1) 12
  rw [show (1+(9/41:ℝ))/(1-(9/41:ℝ)) = (25/16:ℝ) by norm_num] at hlo25
  norm_num [Finset.sum_range_succ] at hlo25
  have hhi25 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (9/41:ℝ) by norm_num) (by norm_num : (9/41:ℝ) < 1) 12
  rw [show (1+(9/41:ℝ))/(1-(9/41:ℝ)) = (25/16:ℝ) by norm_num] at hhi25
  norm_num [Finset.sum_range_succ] at hhi25
  have hlog40 : Real.log 40 = (5:ℝ)*Real.log 2 + Real.log (5/4:ℝ) := by
    calc Real.log 40 = Real.log ((2:ℝ)^5 * (5/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo40 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hlo40
  norm_num [Finset.sum_range_succ] at hlo40
  have hhi40 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hhi40
  norm_num [Finset.sum_range_succ] at hhi40
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : -(((15 : ℝ) / 40) * (Real.log ((15 : ℝ) / 40) / Real.log 2) +
      ((25 : ℝ) / 40) * (Real.log ((25 : ℝ) / 40) / Real.log 2)) =
      - (((15 : ℝ) / 40) * (Real.log 15 - Real.log 40) +
         ((25 : ℝ) / 40) * (Real.log 25 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (15 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num), Real.log_div (show (25 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog15, hlog25, hlog40]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo15, hhi15, hlo25, hhi25, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
