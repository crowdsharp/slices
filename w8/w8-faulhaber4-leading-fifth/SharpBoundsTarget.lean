/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w8/w8-faulhaber4-leading-fifth/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Leading Asymptotic Coefficient of the Sum of First n Fourth Powers (∑ k⁴ ~ C n⁵, Exact C = 1/5) (`w8-faulhaber4-leading-fifth`):
    Leading term 6n⁵/30 = (1/5)n⁵ matches ∫_0^1 x⁴ dx = 1/5. -/
def target_pred (C : ℝ) : Prop := (1 / 5 : ℝ) ≤ C ∧ C ≤ 1 / 5

theorem target_bound : target_pred (1 / 5) := by
  exact ⟨le_rfl, le_rfl⟩

#print axioms target_bound

end SharpBounds
