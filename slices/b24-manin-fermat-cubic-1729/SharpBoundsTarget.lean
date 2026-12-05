/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-manin-fermat-cubic-1729/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: off-line integer point on the Fermat cubic surface
    `a³ + b³ = c³ + d³` with distinct positive pairs and max height `≤ C` (`C = 12` gives `1729`). -/
def B24ManinFermatCubic1729Bound (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ 0 < c ∧ c < d ∧ a ≠ c ∧
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 ∧ (max b d : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24ManinFermatCubic1729Bound (12 : ℝ) := by
  refine ⟨1, 12, 9, 10, ?_⟩ <;> norm_num

#print axioms SharpBounds.target_bound
