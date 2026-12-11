/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-jordan-sine-slope-2-over-pi/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Jordan's Sine Inequality Sharp Lower Slope on [0, π/2] (sin x ≥ C · x, C = 2/π) (`w6-jordan-sine-slope-2-over-pi`):
    Exact optimal lower slope 2/π in Jordan's inequality on [0, π/2]. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : ℝ), 0 ≤ x → x ≤ Real.pi / 2 → C * x ≤ Real.sin x



theorem target_bound : target_pred (6366197723675813430740/10000000000000000000000) := by
  refine ⟨by norm_num, fun x h₀ h₁ => ?_⟩
  have hs : (6366197723675813430740/10000000000000000000000 : ℝ) ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    have h := Real.pi_lt_d20
    linarith
  exact (mul_le_mul_of_nonneg_right hs h₀).trans (Real.mul_le_sin h₀ h₁)

end SharpBounds

#print axioms SharpBounds.target_bound
