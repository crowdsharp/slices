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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-9-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(9/40) ≥ C (≈ 0.7692 bits) (Exact Shannon binary entropy at p = 9/40 = 0.225). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((9 : ℝ) / 40) * (Real.log ((9 : ℝ) / 40) / Real.log 2) +
    (((31 : ℝ) / 40) * (Real.log ((31 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (769 / 1000) := by
  unfold target_pred
  have hlog9 : Real.log 9 = (3:ℝ)*Real.log 2 + Real.log (9/8:ℝ) := by
    calc Real.log 9 = Real.log ((2:ℝ)^3 * (9/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo9 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/17:ℝ) by norm_num) (by norm_num : (1/17:ℝ) < 1) 12
  rw [show (1+(1/17:ℝ))/(1-(1/17:ℝ)) = (9/8:ℝ) by norm_num] at hlo9
  norm_num [Finset.sum_range_succ] at hlo9
  have hhi9 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/17:ℝ) by norm_num) (by norm_num : (1/17:ℝ) < 1) 12
  rw [show (1+(1/17:ℝ))/(1-(1/17:ℝ)) = (9/8:ℝ) by norm_num] at hhi9
  norm_num [Finset.sum_range_succ] at hhi9
  have hlog31 : Real.log 31 = (4:ℝ)*Real.log 2 + Real.log (31/16:ℝ) := by
    calc Real.log 31 = Real.log ((2:ℝ)^4 * (31/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo31 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (15/47:ℝ) by norm_num) (by norm_num : (15/47:ℝ) < 1) 12
  rw [show (1+(15/47:ℝ))/(1-(15/47:ℝ)) = (31/16:ℝ) by norm_num] at hlo31
  norm_num [Finset.sum_range_succ] at hlo31
  have hhi31 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (15/47:ℝ) by norm_num) (by norm_num : (15/47:ℝ) < 1) 12
  rw [show (1+(15/47:ℝ))/(1-(15/47:ℝ)) = (31/16:ℝ) by norm_num] at hhi31
  norm_num [Finset.sum_range_succ] at hhi31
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
  have he : -(((9 : ℝ) / 40) * (Real.log ((9 : ℝ) / 40) / Real.log 2) +
      ((31 : ℝ) / 40) * (Real.log ((31 : ℝ) / 40) / Real.log 2)) =
      - (((9 : ℝ) / 40) * (Real.log 9 - Real.log 40) +
         ((31 : ℝ) / 40) * (Real.log 31 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (9 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    try rw [Real.log_div (show (31 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog9, hlog31, hlog40]
  try simp only [Real.log_one, add_zero, zero_mul]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo9, hhi9, hlo31, hhi31, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
