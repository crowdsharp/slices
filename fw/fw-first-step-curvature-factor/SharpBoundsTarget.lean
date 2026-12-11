/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FwFirstStepCurvatureFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FwFirstStepCurvatureFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fw/fw-first-step-curvature-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Frank–Wolfe First-Step (γ₀ = 1) Curvature Bound Factor (`fw-first-step-curvature-factor`):
    Exact first-step suboptimality factor 1/2 in Frank–Wolfe conditional gradient optimization. -/
def FwFirstStepCurvatureFactorBound (C : ℝ) : Prop :=
  ∀ (f0 f1 f_star gap C_f : ℝ),
    0 ≤ C_f → gap ≤ f_star - f0 → f1 ≤ f0 + gap + (1 / 2 : ℝ) * C_f →
    f1 - f_star ≤ C * C_f

theorem target_bound : FwFirstStepCurvatureFactorBound (1/2) := by
  intro f0 f1 f_star gap C_f _ hg hf
  linarith only [hg, hf]

theorem coefficient_floor (C : ℝ) (h : FwFirstStepCurvatureFactorBound C) : (1/2 : ℝ) ≤ C := by
  have hh := h 0 (1/2) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  simpa using hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
