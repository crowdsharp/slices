module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n18/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(18!/18^{18}) ≤ C (≈ 15.63) (Logarithmic van der Waerden permanent bound at dimension n = 18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (18 : ℝ) * Real.log (18 : ℝ) - Real.log (Nat.factorial 18 : ℝ) ≤ C

theorem target_bound : target_pred (1589 / 100) := by
  unfold target_pred
  have hlog18 : Real.log 18 = (4:ℝ)*Real.log 2 + Real.log (9/8:ℝ) := by
    calc Real.log 18 = Real.log ((2:ℝ)^4 * (9/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo18 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/17:ℝ) by norm_num) (by norm_num : (1/17:ℝ) < 1) 12
  rw [show (1+(1/17:ℝ))/(1-(1/17:ℝ)) = (9/8:ℝ) by norm_num] at hlo18
  norm_num [Finset.sum_range_succ] at hlo18
  have hhi18 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/17:ℝ) by norm_num) (by norm_num : (1/17:ℝ) < 1) 12
  rw [show (1+(1/17:ℝ))/(1-(1/17:ℝ)) = (9/8:ℝ) by norm_num] at hhi18
  norm_num [Finset.sum_range_succ] at hhi18
  have hlog6402373705728000 : Real.log 6402373705728000 = (52:ℝ)*Real.log 2 + Real.log (97692469875/68719476736:ℝ) := by
    calc Real.log 6402373705728000 = Real.log ((2:ℝ)^52 * (97692469875/68719476736:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo6402373705728000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (28972993139/166411946611:ℝ) by norm_num) (by norm_num : (28972993139/166411946611:ℝ) < 1) 12
  rw [show (1+(28972993139/166411946611:ℝ))/(1-(28972993139/166411946611:ℝ)) = (97692469875/68719476736:ℝ) by norm_num] at hlo6402373705728000
  norm_num [Finset.sum_range_succ] at hlo6402373705728000
  have hhi6402373705728000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (28972993139/166411946611:ℝ) by norm_num) (by norm_num : (28972993139/166411946611:ℝ) < 1) 12
  rw [show (1+(28972993139/166411946611:ℝ))/(1-(28972993139/166411946611:ℝ)) = (97692469875/68719476736:ℝ) by norm_num] at hhi6402373705728000
  norm_num [Finset.sum_range_succ] at hhi6402373705728000
  rw [show (Nat.factorial 18 : ℝ) = 6402373705728000 by norm_num [Nat.factorial]]
  rw [hlog18, hlog6402373705728000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo18, hhi18, hlo6402373705728000, hhi6402373705728000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
