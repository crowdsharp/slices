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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-11-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(11/40) ≥ C (≈ 0.8485 bits) (Exact Shannon binary entropy at p = 11/40 = 0.275). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((11 : ℝ) / 40) * (Real.log ((11 : ℝ) / 40) / Real.log 2) +
    (((29 : ℝ) / 40) * (Real.log ((29 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (106 / 125) := by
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
  have hlog29 : Real.log 29 = (4:ℝ)*Real.log 2 + Real.log (29/16:ℝ) := by
    calc Real.log 29 = Real.log ((2:ℝ)^4 * (29/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo29 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (13/45:ℝ) by norm_num) (by norm_num : (13/45:ℝ) < 1) 12
  rw [show (1+(13/45:ℝ))/(1-(13/45:ℝ)) = (29/16:ℝ) by norm_num] at hlo29
  norm_num [Finset.sum_range_succ] at hlo29
  have hhi29 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (13/45:ℝ) by norm_num) (by norm_num : (13/45:ℝ) < 1) 12
  rw [show (1+(13/45:ℝ))/(1-(13/45:ℝ)) = (29/16:ℝ) by norm_num] at hhi29
  norm_num [Finset.sum_range_succ] at hhi29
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
  have he : -(((11 : ℝ) / 40) * (Real.log ((11 : ℝ) / 40) / Real.log 2) +
      ((29 : ℝ) / 40) * (Real.log ((29 : ℝ) / 40) / Real.log 2)) =
      - (((11 : ℝ) / 40) * (Real.log 11 - Real.log 40) +
         ((29 : ℝ) / 40) * (Real.log 29 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (11 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    try rw [Real.log_div (show (29 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)]
    ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog11, hlog29, hlog40]
  try simp only [Real.log_one, add_zero, zero_mul]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo11, hhi11, hlo29, hhi29, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
