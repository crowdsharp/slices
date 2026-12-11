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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-12-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(12/40) ≥ C (≈ 0.8813 bits) (Exact Shannon binary entropy at p = 12/40 = 0.300). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((12 : ℝ) / 40) * (Real.log ((12 : ℝ) / 40) / Real.log 2) +
    (((28 : ℝ) / 40) * (Real.log ((28 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (881 / 1000) := by
  unfold target_pred
  have hlog12 : Real.log 12 = (3:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
    calc Real.log 12 = Real.log ((2:ℝ)^3 * (3/2:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo12 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hlo12
  norm_num [Finset.sum_range_succ] at hlo12
  have hhi12 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hhi12
  norm_num [Finset.sum_range_succ] at hhi12
  have hlog28 : Real.log 28 = (4:ℝ)*Real.log 2 + Real.log (7/4:ℝ) := by
    calc Real.log 28 = Real.log ((2:ℝ)^4 * (7/4:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo28 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hlo28
  norm_num [Finset.sum_range_succ] at hlo28
  have hhi28 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/11:ℝ) by norm_num) (by norm_num : (3/11:ℝ) < 1) 12
  rw [show (1+(3/11:ℝ))/(1-(3/11:ℝ)) = (7/4:ℝ) by norm_num] at hhi28
  norm_num [Finset.sum_range_succ] at hhi28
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
  have he : -(((12 : ℝ) / 40) * (Real.log ((12 : ℝ) / 40) / Real.log 2) +
      ((28 : ℝ) / 40) * (Real.log ((28 : ℝ) / 40) / Real.log 2)) =
      - (((12 : ℝ) / 40) * (Real.log 12 - Real.log 40) +
         ((28 : ℝ) / 40) * (Real.log 28 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (12 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num), Real.log_div (show (28 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog12, hlog28, hlog40]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo12, hhi12, hlo28, hhi28, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
