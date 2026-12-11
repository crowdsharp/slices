import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Alon–Boppana Ramanujan bound for `d = 3`-regular graphs: `2 * Real.sqrt (3 - 1) ≤ C` (`2√2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 3
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (2 * Real.sqrt (d - 1) ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (22627417 / 8000000) := by
  unfold target_pred
  refine ⟨by simp, ?_⟩
  have h := (Real.sqrt_le_iff).mpr (show 0 ≤ (22627417 / 16000000 : ℝ) ∧
    (3 : ℝ)-1 ≤ (22627417 / 16000000 : ℝ)^2 by norm_num)
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
