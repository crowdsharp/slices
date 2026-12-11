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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n25/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(25!/25^{25}) ≤ C (≈ 22.47) (Logarithmic van der Waerden permanent bound at dimension n = 25). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (25 : ℝ) * Real.log (25 : ℝ) - Real.log (Nat.factorial 25 : ℝ) ≤ C

theorem target_bound : target_pred (568 / 25) := by
  unfold target_pred
  have hlog25 : Real.log 25 = (4:ℝ)*Real.log 2 + Real.log (25/16:ℝ) := by
    calc Real.log 25 = Real.log ((2:ℝ)^4 * (25/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo25 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (9/41:ℝ) by norm_num) (by norm_num : (9/41:ℝ) < 1) 12
  rw [show (1+(9/41:ℝ))/(1-(9/41:ℝ)) = (25/16:ℝ) by norm_num] at hlo25
  norm_num [Finset.sum_range_succ] at hlo25
  have hhi25 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (9/41:ℝ) by norm_num) (by norm_num : (9/41:ℝ) < 1) 12
  rw [show (1+(9/41:ℝ))/(1-(9/41:ℝ)) = (25/16:ℝ) by norm_num] at hhi25
  norm_num [Finset.sum_range_succ] at hhi25
  have hlog15511210043330985984000000 : Real.log 15511210043330985984000000 = (83:ℝ)*Real.log 2 + Real.log (3698160658676859375/2305843009213693952:ℝ) := by
    calc Real.log 15511210043330985984000000 = Real.log ((2:ℝ)^83 * (3698160658676859375/2305843009213693952:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo15511210043330985984000000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1392317649463165423/6004003667890553327:ℝ) by norm_num) (by norm_num : (1392317649463165423/6004003667890553327:ℝ) < 1) 12
  rw [show (1+(1392317649463165423/6004003667890553327:ℝ))/(1-(1392317649463165423/6004003667890553327:ℝ)) = (3698160658676859375/2305843009213693952:ℝ) by norm_num] at hlo15511210043330985984000000
  norm_num [Finset.sum_range_succ] at hlo15511210043330985984000000
  have hhi15511210043330985984000000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1392317649463165423/6004003667890553327:ℝ) by norm_num) (by norm_num : (1392317649463165423/6004003667890553327:ℝ) < 1) 12
  rw [show (1+(1392317649463165423/6004003667890553327:ℝ))/(1-(1392317649463165423/6004003667890553327:ℝ)) = (3698160658676859375/2305843009213693952:ℝ) by norm_num] at hhi15511210043330985984000000
  norm_num [Finset.sum_range_succ] at hhi15511210043330985984000000
  rw [show (Nat.factorial 25 : ℝ) = 15511210043330985984000000 by norm_num [Nat.factorial]]
  rw [hlog25, hlog15511210043330985984000000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo25, hhi25, hlo15511210043330985984000000, hhi15511210043330985984000000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
