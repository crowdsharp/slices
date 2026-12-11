/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b63-fenchel-young-entropy/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Exponential-entropy Fenchel–Young inequality: `x * y ≤ C * (x * log x - x + exp y)` for `x > 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ, 0 < x → x * y ≤ C * (x * Real.log x - x + Real.exp y)

private theorem entropyCore : ∀ x y : ℝ, 0 < x → x * y ≤ x * Real.log x - x + Real.exp y := by
  intro x y hx
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos y) hx)
  rw [Real.log_div (Real.exp_ne_zero y) hx.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  have heq : x * (Real.exp y / x) = Real.exp y := by
    field_simp
  nlinarith only [hmul, heq]

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro x y hx
  simpa only [one_mul] using entropyCore x y hx

#print axioms target_bound

end SharpBounds
