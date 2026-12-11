import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Heawood's map-coloring formula at genus `g = 1`: `(7 + √(1 + 48*g)) / 2 ≥ C` (exact `7`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let g : ℝ := 1
  (∑ j ∈ Finset.range 28, (1 : ℕ)) = 28 ∧
  (C ≤ (7 + Real.sqrt (1 + 48 * g)) / 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (7) := by
  constructor
  · simp
  · have hs : Real.sqrt 49 = 7 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    norm_num [hs]
end SharpBounds

#print axioms SharpBounds.target_bound
