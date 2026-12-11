/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b63-log-sum-exp-upper/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Log-Sum-Exp smooth max upper gap for 2 variables: `log(exp x + exp y) - max x y ≤ C * log 2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ, Real.log (Real.exp x + Real.exp y) - max x y ≤ C * Real.log 2

private theorem expSumBounds : ∀ x y : ℝ, Real.exp (max x y) ≤ Real.exp x + Real.exp y ∧ Real.exp x + Real.exp y ≤ 2 * Real.exp (max x y) := by
  intro x y
  constructor
  · rcases le_total x y with h | h
    · rw [max_eq_right h]
      linarith only [Real.exp_pos x]
    · rw [max_eq_left h]
      linarith only [Real.exp_pos y]
  · have hx := Real.exp_le_exp.mpr (le_max_left x y)
    have hy := Real.exp_le_exp.mpr (le_max_right x y)
    linarith only [hx, hy]

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro x y
  rw [one_mul, sub_le_iff_le_add]
  have h := Real.log_le_log (add_pos (Real.exp_pos x) (Real.exp_pos y))
    (expSumBounds x y).2
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at h
  exact h

#print axioms target_bound

end SharpBounds
