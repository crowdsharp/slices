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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-10-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(10/40) ≥ C (≈ 0.8113 bits) (Exact Shannon binary entropy at p = 10/40 = 0.250). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((10 : ℝ) / 40) * (Real.log ((10 : ℝ) / 40) / Real.log 2) +
    (((30 : ℝ) / 40) * (Real.log ((30 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (811 / 1000) := by
  unfold target_pred
  have hlog10 : Real.log 10 = (3:ℝ)*Real.log 2 + Real.log (5/4:ℝ) := by
    calc Real.log 10 = Real.log ((2:ℝ)^3 * (5/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo10 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hlo10
  norm_num [Finset.sum_range_succ] at hlo10
  have hhi10 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
  rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hhi10
  norm_num [Finset.sum_range_succ] at hhi10
  have hlog30 : Real.log 30 = (4:ℝ)*Real.log 2 + Real.log (15/8:ℝ) := by
    calc Real.log 30 = Real.log ((2:ℝ)^4 * (15/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo30 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hlo30
  norm_num [Finset.sum_range_succ] at hlo30
  have hhi30 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (7/23:ℝ) by norm_num) (by norm_num : (7/23:ℝ) < 1) 12
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hhi30
  norm_num [Finset.sum_range_succ] at hhi30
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
  have he : -(((10 : ℝ) / 40) * (Real.log ((10 : ℝ) / 40) / Real.log 2) +
      ((30 : ℝ) / 40) * (Real.log ((30 : ℝ) / 40) / Real.log 2)) =
      - (((10 : ℝ) / 40) * (Real.log 10 - Real.log 40) +
         ((30 : ℝ) / 40) * (Real.log 30 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (10 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    try rw [Real.log_div (show (30 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog10, hlog30, hlog40]
  try simp only [Real.log_one, add_zero, zero_mul]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo10, hhi10, hlo30, hhi30, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
