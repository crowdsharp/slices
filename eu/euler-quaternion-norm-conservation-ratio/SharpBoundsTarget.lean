/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/euler-quaternion-norm-conservation-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Quaternion Norm Multiplicativity Ratio ‖q(a, b)‖₂² / (‖a‖₂² ‖b‖₂²) = 1 (`euler-quaternion-norm-conservation-ratio`):
    Exact multiplicative norm conservation constant 1 for Euler–Hamilton quaternions. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ),
    C * ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) ≤
      (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) ^ 2 +
      (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) ^ 2 +
      (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) ^ 2 +
      (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) ^ 2

theorem target_bound : target_prop (1 : ℝ) := by
  refine ⟨le_rfl, ?_⟩
  intro a0 a1 a2 a3 b0 b1 b2 b3
  apply le_of_eq
  ring

#print axioms target_bound

end SharpBounds
