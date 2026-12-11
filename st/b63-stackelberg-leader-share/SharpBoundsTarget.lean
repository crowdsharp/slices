/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b63-stackelberg-leader-share/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Stackelberg leader profit optimization: `∀ qL ∈ [0, a], qL * (a - qL)/2 ≤ (a/2) * (a - a/2)/2` and `1/2 ≥ C` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a qL : ℝ, 0 < a → 0 ≤ qL → qL ≤ a →
    qL * (a - qL) / 2 ≤ (a / 2) * (a - a / 2) / 2 ∧ C * a ≤ a / 2

theorem target_bound : target_pred (1/2) := by
  intro a qL ha hq hqa
  constructor
  · nlinarith only [sq_nonneg (qL - a/2)]
  · linarith

#print axioms target_bound

end SharpBounds
