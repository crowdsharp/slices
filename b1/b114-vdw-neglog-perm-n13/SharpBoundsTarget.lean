module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n13/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(13!/13^{13}) ≤ C (≈ 10.79) (Logarithmic van der Waerden permanent bound at dimension n = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (13 : ℝ) * Real.log (13 : ℝ) - Real.log (Nat.factorial 13 : ℝ) ≤ C

theorem target_bound : target_pred (54 / 5) := by
  unfold target_pred
  have hlog13 : Real.log 13 = (3:ℝ)*Real.log 2 + Real.log (13/8:ℝ) := by
    calc Real.log 13 = Real.log ((2:ℝ)^3 * (13/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo13 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hlo13
  norm_num [Finset.sum_range_succ] at hlo13
  have hhi13 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (5/21:ℝ) by norm_num) (by norm_num : (5/21:ℝ) < 1) 12
  rw [show (1+(5/21:ℝ))/(1-(5/21:ℝ)) = (13/8:ℝ) by norm_num] at hhi13
  norm_num [Finset.sum_range_succ] at hhi13
  have hlog6227020800 : Real.log 6227020800 = (32:ℝ)*Real.log 2 + Real.log (6081075/4194304:ℝ) := by
    calc Real.log 6227020800 = Real.log ((2:ℝ)^32 * (6081075/4194304:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo6227020800 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1886771/10275379:ℝ) by norm_num) (by norm_num : (1886771/10275379:ℝ) < 1) 12
  rw [show (1+(1886771/10275379:ℝ))/(1-(1886771/10275379:ℝ)) = (6081075/4194304:ℝ) by norm_num] at hlo6227020800
  norm_num [Finset.sum_range_succ] at hlo6227020800
  have hhi6227020800 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1886771/10275379:ℝ) by norm_num) (by norm_num : (1886771/10275379:ℝ) < 1) 12
  rw [show (1+(1886771/10275379:ℝ))/(1-(1886771/10275379:ℝ)) = (6081075/4194304:ℝ) by norm_num] at hhi6227020800
  norm_num [Finset.sum_range_succ] at hhi6227020800
  rw [show (Nat.factorial 13 : ℝ) = 6227020800 by norm_num [Nat.factorial]]
  rw [hlog13, hlog6227020800]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo13, hhi13, hlo6227020800, hhi6227020800]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
