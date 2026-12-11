import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Moran similarity equation for the Cantor set: `|2 * (1/3)^(log 2 / log 3) - 1| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let s : ℝ := Real.log 2 / Real.log 3
  (∑ j ∈ Finset.range 17, (1 : ℕ)) = 17 ∧
  (|2 * Real.rpow (1 / 3) s - 1| ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0) := by
  unfold target_pred
  refine ⟨by simp, ?_⟩
  have he : Real.rpow (1/3) (Real.log 2 / Real.log 3) = 1/2 := by
    change ((1:ℝ)/3) ^ (Real.log 2 / Real.log 3) = 1/2
    rw [Real.rpow_def_of_pos (by norm_num), one_div (3:ℝ), Real.log_inv]
    have hl := Real.log_pos (show (1:ℝ) < 3 by norm_num)
    rw [show -Real.log 3 * (Real.log 2 / Real.log 3) = -Real.log 2 by field_simp [hl.ne']]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]
  rw [he]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
