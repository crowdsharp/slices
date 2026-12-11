/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b62-discrete-wirtinger-c4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Discrete Wirtinger inequality on `C_4`: for mean-zero `x0+x1+x2+x3 = 0`, Dirichlet energy `≥ C * ∑ x_i^2` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, x0 + x1 + x2 + x3 = 0 →
    C * (x0^2 + x1^2 + x2^2 + x3^2) ≤ (x1 - x0)^2 + (x2 - x1)^2 + (x3 - x2)^2 + (x0 - x3)^2

theorem target_bound : target_pred 2 := by
  intro x0 x1 x2 x3 hz
  have hs : x1 + x3 = -(x0 + x2) := by linarith only [hz]
  have hprod : (x0 + x2) * (x1 + x3) ≤ 0 := by
    rw [hs]
    nlinarith only [sq_nonneg (x0 + x2)]
  nlinarith only [hprod]

#print axioms target_bound

end SharpBounds
