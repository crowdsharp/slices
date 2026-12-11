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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-7-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(7/40) ≥ C (≈ 0.6690 bits) (Exact Shannon binary entropy at p = 7/40 = 0.175). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((7 : ℝ) / 40) * (Real.log ((7 : ℝ) / 40) / Real.log 2) +
    (((33 : ℝ) / 40) * (Real.log ((33 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (669 / 1000) := by
  unfold target_pred
  have hlog7 : Real.log 7 = (2:ℝ)*Real.log 2 + Real.log (7/4:ℝ) := by
    calc Real.log 7 = Real.log ((2:ℝ)^2 * (7/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo7 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hlo7
  norm_num [Finset.sum_range_succ] at hlo7
  have hhi7 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hhi7
  norm_num [Finset.sum_range_succ] at hhi7
  have hlog33 : Real.log 33 = (5:ℝ)*Real.log 2 + Real.log (33/32:ℝ) := by
    calc Real.log 33 = Real.log ((2:ℝ)^5 * (33/32:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo33 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/65:ℝ) by norm_num) (by norm_num : (1/65:ℝ) < 1) 12
  rw [show (1+(1/65:ℝ))/(1-(1/65:ℝ)) = (33/32:ℝ) by norm_num] at hlo33
  norm_num [Finset.sum_range_succ] at hlo33
  have hhi33 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/65:ℝ) by norm_num) (by norm_num : (1/65:ℝ) < 1) 12
  rw [show (1+(1/65:ℝ))/(1-(1/65:ℝ)) = (33/32:ℝ) by norm_num] at hhi33
  norm_num [Finset.sum_range_succ] at hhi33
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
  have he : -(((7 : ℝ) / 40) * (Real.log ((7 : ℝ) / 40) / Real.log 2) +
      ((33 : ℝ) / 40) * (Real.log ((33 : ℝ) / 40) / Real.log 2)) =
      - (((7 : ℝ) / 40) * (Real.log 7 - Real.log 40) +
         ((33 : ℝ) / 40) * (Real.log 33 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (7 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    try rw [Real.log_div (show (33 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog7, hlog33, hlog40]
  try simp only [Real.log_one, add_zero, zero_mul]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo7, hhi7, hlo33, hhi33, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
