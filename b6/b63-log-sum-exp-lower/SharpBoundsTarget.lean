/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b63-log-sum-exp-lower/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Log-Sum-Exp lower envelope: `C ≤ log(exp x + exp y) - max x y` for all `x y : ℝ` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℝ, C ≤ Real.log (Real.exp x + Real.exp y) - max x y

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

theorem target_bound : target_pred (0) := by
  intro x y
  rw [le_sub_iff_add_le, zero_add, ← Real.log_exp (max x y)]
  exact Real.log_le_log (Real.exp_pos _) (expSumBounds x y).1

#print axioms target_bound

end SharpBounds
