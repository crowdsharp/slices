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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mm/b99-mm-fawzi-alphatensor-4x4-47/ (exclude .lake/) -/


namespace SharpBounds

/-- AlphaTensor (2022) 4×4 mod-2 Exponent log₄(47) ≤ C (≈ 2.7773) (Explicit matrix-multiplication tensor rank bound log_4(47)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Real.log (47 : ℝ) / Real.log (4 : ℝ) ≤ C

theorem target_bound : target_pred (707 / 250) := by
  unfold target_pred
  have hlog47 : Real.log 47 = (5:ℝ)*Real.log 2 + Real.log (47/32:ℝ) := by
    calc Real.log 47 = Real.log ((2:ℝ)^5 * (47/32:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo47 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (15/79:ℝ) by norm_num) (by norm_num : (15/79:ℝ) < 1) 12
  rw [show (1+(15/79:ℝ))/(1-(15/79:ℝ)) = (47/32:ℝ) by norm_num] at hlo47
  norm_num [Finset.sum_range_succ] at hlo47
  have hhi47 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (15/79:ℝ) by norm_num) (by norm_num : (15/79:ℝ) < 1) 12
  rw [show (1+(15/79:ℝ))/(1-(15/79:ℝ)) = (47/32:ℝ) by norm_num] at hhi47
  norm_num [Finset.sum_range_succ] at hhi47
  have hlog4 : Real.log 4 = (2:ℝ)*Real.log 2 + Real.log (1:ℝ) := by
    calc Real.log 4 = Real.log ((2:ℝ)^2 * (1:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ h).mpr
  rw [hlog47, hlog4]
  simp only [Real.log_one,add_zero,zero_mul]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo47, hhi47]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
