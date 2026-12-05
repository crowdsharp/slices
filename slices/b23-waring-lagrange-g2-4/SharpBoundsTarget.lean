/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-waring-lagrange-g2-4/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.SumFourSquares
namespace SharpBounds

/-- Airtight Mathlib-bound spec: every natural number is a sum of at most `g` squares
    (Lagrange's theorem: `g = 4` is exact optimal). -/
def B23WaringLagrangeG24Bound (g : ℝ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ g ∧
    ∀ n : ℕ, ∃ a : Fin k → ℕ, (∑ i : Fin k, (a i) ^ 2) = n

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23WaringLagrangeG24Bound (4 : ℝ) := by
  refine ⟨4, by norm_num, ?_⟩
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨![a, b, c, d], by simpa [Fin.sum_univ_succ, add_assoc] using h⟩

#print axioms SharpBounds.target_bound
