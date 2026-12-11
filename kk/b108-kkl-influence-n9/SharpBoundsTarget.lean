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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kk/b108-kkl-influence-n9/ (exclude .lake/) -/


namespace SharpBounds

/-- KKL Maximal Coordinate Influence Scale (log 9)/9 ≥ C (≈ 0.2441) (Kahn–Kalai–Linial (1988) influence threshold at n = 9 variables). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (9 : ℝ) / (9 : ℝ)

theorem target_bound : target_pred (2441 / 10000) := by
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
  apply (le_div_iff₀ (by norm_num : 0 < (9 : ℝ))).mpr
  rw [hlog9]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo9, hhi9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
