/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-euler-four-square-norm-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Euler Four-Square Quaternion Norm Multiplicativity Constant (C = 1) (`w6-euler-four-square-norm-ratio`):
    Exact multiplicativity constant 1 for the 4-dimensional quaternion norm. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ),
    C * ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)) ≤
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 +
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 +
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 +
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro a b c d e f g h
  apply le_of_eq
  ring

#print axioms target_bound

end SharpBounds
