/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-euler-powers-k4-2-vs-2/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: distinct positive pairs `(a,b)` and `(c,d)` with
    `a⁴ + b⁴ = c⁴ + d⁴ ≤ C` (Euler's minimal 1772 solution: `C = 635318657`). -/
def B23EulerPowersK42Vs2Bound (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ 0 < c ∧ c < d ∧ a ≠ c ∧
    a ^ 4 + b ^ 4 = c ^ 4 + d ^ 4 ∧ ((a ^ 4 + b ^ 4 : ℕ) : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23EulerPowersK42Vs2Bound (635318657 : ℝ) := by
  refine ⟨59, 158, 133, 134, ?_⟩ <;> norm_num

#print axioms SharpBounds.target_bound
