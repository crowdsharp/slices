import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Alon–Boppana Ramanujan bound for `d = 6`-regular LPS graphs: `2 * Real.sqrt (6 - 1) ≤ C` (`2√5`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 6
  (∑ j ∈ Finset.range 19, (1 : ℕ)) = 19 ∧
  (2 * Real.sqrt (d - 1) ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (894427191 / 200000000) := by
  unfold target_pred
  refine ⟨by simp, ?_⟩
  have h := (Real.sqrt_le_iff).mpr (show 0 ≤ (894427191 / 400000000 : ℝ) ∧
    (6 : ℝ)-1 ≤ (894427191 / 400000000 : ℝ)^2 by norm_num)
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
