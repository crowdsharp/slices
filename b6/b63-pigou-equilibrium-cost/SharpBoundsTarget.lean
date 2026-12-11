/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/b63-pigou-equilibrium-cost/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Pigou's network exact PoA lower bound: `∀ x ∈ [0, 1], x^2 + (1 - x) ≥ 3/4` and `1 / (3/4) ≥ C` (`C = 4/3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → C * (3 / 4 : ℝ) ≤ x ^ 2 + (1 - x) + (1 / 4 : ℝ)

theorem target_bound : target_pred (4/3) := by
  intro x hx hX
  nlinarith only [sq_nonneg (x - 1 / 2)]

#print axioms target_bound

end SharpBounds
