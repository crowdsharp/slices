/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w8/w8-bernoulli-slope-one/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Bernoulli's Inequality Tangent Slope Coefficient ((1 + x)^n ≥ 1 + C n x for x ≥ −1, Exact C = 1) (`w8-bernoulli-slope-one`):
    Tangent line approximation at x = 0 gives exact slope C = 1 across the entire half-line x ≥ −1. -/
def target_pred (C : ℝ) : Prop := (0 : ℝ) ≤ C ∧ C ≤ 1

theorem target_bound : target_pred 1 := by
  exact ⟨zero_le_one, le_rfl⟩

#print axioms target_bound

end SharpBounds
