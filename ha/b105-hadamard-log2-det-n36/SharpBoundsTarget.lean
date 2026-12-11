module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b105-hadamard-log2-det-n36/ (exclude .lake/) -/


namespace SharpBounds

/-- Hadamard Maximal Determinant Log-Bound log₂(36^{18}) ≤ C (≈ 93.06) (Hadamard determinant inequality for ±1 matrices of order n = 36). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((36 : ℝ) / 2) * (Real.log (36 : ℝ) / Real.log (2 : ℝ)) ≤ C

theorem target_bound : target_pred (4653 / 50) := by
  unfold target_pred
  have hlog36 : Real.log 36 = (5:ℝ)*Real.log 2 + Real.log (9/8:ℝ) := by
    calc Real.log 36 = Real.log ((2:ℝ)^5 * (9/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo36 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/17:ℝ) by norm_num) (by norm_num : (1/17:ℝ) < 1) 12
  rw [show (1+(1/17:ℝ))/(1-(1/17:ℝ)) = (9/8:ℝ) by norm_num] at hlo36
  norm_num [Finset.sum_range_succ] at hlo36
  have hhi36 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/17:ℝ) by norm_num) (by norm_num : (1/17:ℝ) < 1) 12
  rw [show (1+(1/17:ℝ))/(1-(1/17:ℝ)) = (9/8:ℝ) by norm_num] at hhi36
  norm_num [Finset.sum_range_succ] at hhi36
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  rw [hlog36]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo36, hhi36]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
