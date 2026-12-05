/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-gauss-class-pell-d61-unit/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: non-trivial Pell solution `x² - 61·y² = 1` with `x ≤ C`
    (minimal solution: `x = 1766319049`, `y = 226153980`). -/
def B24GaussClassPellD61UnitBound (C : ℝ) : Prop :=
  ∃ x y : ℕ, 0 < y ∧ x ^ 2 = 61 * y ^ 2 + 1 ∧ (x : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24GaussClassPellD61UnitBound (1766319049 : ℝ) := by
  refine ⟨1766319049, 226153980, ?_⟩ <;> norm_num

#print axioms SharpBounds.target_bound
