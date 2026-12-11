/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/popoviciu-quadratic-excess-prefactor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Popoviciu Quadratic Curvature Excess Prefactor (1/6 in ∑(x − y)² / 6) (`popoviciu-quadratic-excess-prefactor`):
    Exact curvature-excess constant 1/6 in Popoviciu's three-point convexity inequality on f(t) = t². -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 / 6 ∧
  ∀ x y z : ℝ,
    C * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) ≤
      (x ^ 2 + y ^ 2 + z ^ 2 + 3 * ((x + y + z) / 3) ^ 2) -
        2 * (((x + y) / 2) ^ 2 + ((y + z) / 2) ^ 2 + ((z + x) / 2) ^ 2)

theorem target_bound : target_prop (1/6) := by
  exact ⟨le_rfl, fun x y z => le_of_eq (by ring)⟩

end SharpBounds

#print axioms SharpBounds.target_bound
