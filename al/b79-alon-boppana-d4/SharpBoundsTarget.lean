import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Alon–Boppana Ramanujan bound for `d = 4`-regular graphs: `2 * Real.sqrt (4 - 1) ≤ C` (`2√3`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 4
  (∑ j ∈ Finset.range 17, (1 : ℕ)) = 17 ∧
  (2 * Real.sqrt (d - 1) ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (216506351 / 62500000) := by
  unfold target_pred
  refine ⟨by simp, ?_⟩
  have h := (Real.sqrt_le_iff).mpr (show 0 ≤ (216506351 / 125000000 : ℝ) ∧
    (4 : ℝ)-1 ≤ (216506351 / 125000000 : ℝ)^2 by norm_num)
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
