module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vi/b80-vicsek-fractal-dim/ (exclude .lake/) -/


namespace SharpBounds

/-- Hausdorff dimension of the Vicsek fractal `Real.log 5 / Real.log 3 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := Real.log 5 / Real.log 3
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ d)

theorem target_bound : target_pred (146497 / 100000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · have hlog5 : Real.log 5 = (2:ℝ)*Real.log 2 + Real.log (5/4:ℝ) := by
      calc Real.log 5 = Real.log ((2:ℝ)^2 * (5/4:ℝ)) := by norm_num
           _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
    have hlo5 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
    rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hlo5
    norm_num [Finset.sum_range_succ] at hlo5
    have hhi5 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/9:ℝ) by norm_num) (by norm_num : (1/9:ℝ) < 1) 12
    rw [show (1+(1/9:ℝ))/(1-(1/9:ℝ)) = (5/4:ℝ) by norm_num] at hhi5
    norm_num [Finset.sum_range_succ] at hhi5
    have hlog3 : Real.log 3 = (1:ℝ)*Real.log 2 + Real.log (3/2:ℝ) := by
      calc Real.log 3 = Real.log ((2:ℝ)^1 * (3/2:ℝ)) := by norm_num
           _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
    have hlo3 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
    rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hlo3
    norm_num [Finset.sum_range_succ] at hlo3
    have hhi3 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/5:ℝ) by norm_num) (by norm_num : (1/5:ℝ) < 1) 12
    rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hhi3
    norm_num [Finset.sum_range_succ] at hhi3
    have hd : 0 < Real.log 3 := Real.log_pos (by norm_num)
    apply (le_div_iff₀ hd).mpr
    rw [hlog5, hlog3]
    try simp only [Real.log_one,add_zero]
    linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo5, hhi5, hlo3, hhi3]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
