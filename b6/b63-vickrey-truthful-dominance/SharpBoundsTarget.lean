/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vi/b63-vickrey-truthful-dominance/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Vickrey 2nd-price auction truthfulness: bidding `v` yields utility `≥` bidding `b` against any competing price `p` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ v b p : ℝ,
    let u := fun bid : ℝ => if p ≤ bid then v - p else 0
    C ≤ u v - u b

theorem target_bound : target_pred (0) := by
  intro v b p
  dsimp only
  by_cases h₁ : p ≤ v <;> by_cases h₂ : p ≤ b <;> simp [h₁, h₂] <;> linarith

#print axioms target_bound

end SharpBounds
