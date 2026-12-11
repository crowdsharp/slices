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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n23/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(23!/23^{23}) ≤ C (≈ 20.51) (Logarithmic van der Waerden permanent bound at dimension n = 23). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (23 : ℝ) * Real.log (23 : ℝ) - Real.log (Nat.factorial 23 : ℝ) ≤ C

theorem target_bound : target_pred (519 / 25) := by
  unfold target_pred
  have hlog23 : Real.log 23 = (4:ℝ)*Real.log 2 + Real.log (23/16:ℝ) := by
    calc Real.log 23 = Real.log ((2:ℝ)^4 * (23/16:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo23 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (7/39:ℝ) by norm_num) (by norm_num : (7/39:ℝ) < 1) 12
  rw [show (1+(7/39:ℝ))/(1-(7/39:ℝ)) = (23/16:ℝ) by norm_num] at hlo23
  norm_num [Finset.sum_range_succ] at hlo23
  have hhi23 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (7/39:ℝ) by norm_num) (by norm_num : (7/39:ℝ) < 1) 12
  rw [show (1+(7/39:ℝ))/(1-(7/39:ℝ)) = (23/16:ℝ) by norm_num] at hhi23
  norm_num [Finset.sum_range_succ] at hhi23
  have hlog25852016738884976640000 : Real.log 25852016738884976640000 = (74:ℝ)*Real.log 2 + Real.log (49308808782358125/36028797018963968:ℝ) := by
    calc Real.log 25852016738884976640000 = Real.log ((2:ℝ)^74 * (49308808782358125/36028797018963968:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo25852016738884976640000 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (13280011763394157/85337605801322093:ℝ) by norm_num) (by norm_num : (13280011763394157/85337605801322093:ℝ) < 1) 12
  rw [show (1+(13280011763394157/85337605801322093:ℝ))/(1-(13280011763394157/85337605801322093:ℝ)) = (49308808782358125/36028797018963968:ℝ) by norm_num] at hlo25852016738884976640000
  norm_num [Finset.sum_range_succ] at hlo25852016738884976640000
  have hhi25852016738884976640000 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (13280011763394157/85337605801322093:ℝ) by norm_num) (by norm_num : (13280011763394157/85337605801322093:ℝ) < 1) 12
  rw [show (1+(13280011763394157/85337605801322093:ℝ))/(1-(13280011763394157/85337605801322093:ℝ)) = (49308808782358125/36028797018963968:ℝ) by norm_num] at hhi25852016738884976640000
  norm_num [Finset.sum_range_succ] at hhi25852016738884976640000
  rw [show (Nat.factorial 23 : ℝ) = 25852016738884976640000 by norm_num [Nat.factorial]]
  rw [hlog23, hlog25852016738884976640000]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo23, hhi23, hlo25852016738884976640000, hhi25852016738884976640000]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
