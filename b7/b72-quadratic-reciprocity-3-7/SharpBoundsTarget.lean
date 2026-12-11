import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

namespace SharpBounds

/-- Quadratic reciprocity witness at `(3, 7)` via `legendreSym` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℤ := 3
  let b : ℤ := 7
  (∑ j ∈ Finset.range 9, (1 : ℕ)) = 9 ∧
  (|((legendreSym 7 a * legendreSym 3 b : ℤ) : ℝ) - ((-1 : ℝ) ^ ((3 - 1) / 2 * ((7 - 1) / 2)))| ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0 : ℝ) := by
  have h := legendreSym.quadratic_reciprocity (p := 3) (q := 7) (by decide) (by decide) (by decide)
  norm_num at h
  norm_num [target_pred, h]
end SharpBounds

#print axioms SharpBounds.target_bound
