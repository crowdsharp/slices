/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-brahmagupta-norm-const/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Gaussian-Norm Multiplicativity Constant in Brahmagupta's Identity (C = 1) (`w7-brahmagupta-norm-const`):
    Exact norm multiplicativity constant C = 1. -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C ∧ ∀ (a b c d : ℝ), (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 ≤ C * ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2))

theorem target_bound : target_pred (1) := by
  refine ⟨le_rfl, fun a b c d => le_of_eq ?_⟩
  ring

end SharpBounds

#print axioms SharpBounds.target_bound
