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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b114-vdw-neglog-perm-n9/ (exclude .lake/) -/


namespace SharpBounds

/-- van der Waerden Log-Permanent Bound -log(9!/9^{9}) ≤ C (≈ 6.97) (Logarithmic van der Waerden permanent bound at dimension n = 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (9 : ℝ) * Real.log (9 : ℝ) - Real.log (Nat.factorial 9 : ℝ) ≤ C

theorem target_bound : target_pred (349 / 50) := by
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
  have hlog362880 : Real.log 362880 = (18:ℝ)*Real.log 2 + Real.log (2835/2048:ℝ) := by
    calc Real.log 362880 = Real.log ((2:ℝ)^18 * (2835/2048:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo362880 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (787/4883:ℝ) by norm_num) (by norm_num : (787/4883:ℝ) < 1) 12
  rw [show (1+(787/4883:ℝ))/(1-(787/4883:ℝ)) = (2835/2048:ℝ) by norm_num] at hlo362880
  norm_num [Finset.sum_range_succ] at hlo362880
  have hhi362880 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (787/4883:ℝ) by norm_num) (by norm_num : (787/4883:ℝ) < 1) 12
  rw [show (1+(787/4883:ℝ))/(1-(787/4883:ℝ)) = (2835/2048:ℝ) by norm_num] at hhi362880
  norm_num [Finset.sum_range_succ] at hhi362880
  rw [show (Nat.factorial 9 : ℝ) = 362880 by norm_num [Nat.factorial]]
  rw [hlog9, hlog362880]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo9, hhi9, hlo362880, hhi362880]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
