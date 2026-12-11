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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b119-binary-entropy-14-40/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Binary Entropy H₂(14/40) ≥ C (≈ 0.9341 bits) (Exact Shannon binary entropy at p = 14/40 = 0.350). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ -(((14 : ℝ) / 40) * (Real.log ((14 : ℝ) / 40) / Real.log 2) +
    (((26 : ℝ) / 40) * (Real.log ((26 : ℝ) / 40) / Real.log 2)))

theorem target_bound : target_pred (467 / 500) := by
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
  have hlog26 : Real.log 26 = (4:ℝ)*Real.log 2 + Real.log (13/8:ℝ) := by
    calc Real.log 26 = Real.log ((2:ℝ)^4 * (13/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo26 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hlo26
  norm_num [Finset.sum_range_succ] at hlo26
  have hhi26 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hhi26
  norm_num [Finset.sum_range_succ] at hhi26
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
  have he : -(((14 : ℝ) / 40) * (Real.log ((14 : ℝ) / 40) / Real.log 2) +
      ((26 : ℝ) / 40) * (Real.log ((26 : ℝ) / 40) / Real.log 2)) =
      - (((14 : ℝ) / 40) * (Real.log 14 - Real.log 40) +
         ((26 : ℝ) / 40) * (Real.log 26 - Real.log 40)) / Real.log 2 := by
    rw [Real.log_div (show (14 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num), Real.log_div (show (26 : ℝ) ≠ 0 by norm_num) (show (40 : ℝ) ≠ 0 by norm_num)] <;> ring
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  rw [hlog14, hlog26, hlog40]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo14, hhi14, hlo26, hhi26, hlo40, hhi40]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
