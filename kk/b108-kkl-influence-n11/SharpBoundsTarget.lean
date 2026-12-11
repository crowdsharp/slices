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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kk/b108-kkl-influence-n11/ (exclude .lake/) -/


namespace SharpBounds

/-- KKL Maximal Coordinate Influence Scale (log 11)/11 ≥ C (≈ 0.2180) (Kahn–Kalai–Linial (1988) influence threshold at n = 11 variables). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (11 : ℝ) / (11 : ℝ)

theorem target_bound : target_pred (2179 / 10000) := by
  unfold target_pred
  have hlog11 : Real.log 11 = (3:ℝ)*Real.log 2 + Real.log (11/8:ℝ) := by
    calc Real.log 11 = Real.log ((2:ℝ)^3 * (11/8:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo11 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (3/19:ℝ) by norm_num) (by norm_num : (3/19:ℝ) < 1) 12
  rw [show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at hlo11
  norm_num [Finset.sum_range_succ] at hlo11
  have hhi11 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (3/19:ℝ) by norm_num) (by norm_num : (3/19:ℝ) < 1) 12
  rw [show (1+(3/19:ℝ))/(1-(3/19:ℝ)) = (11/8:ℝ) by norm_num] at hhi11
  norm_num [Finset.sum_range_succ] at hhi11
  apply (le_div_iff₀ (by norm_num : 0 < (11 : ℝ))).mpr
  rw [hlog11]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo11, hhi11]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
