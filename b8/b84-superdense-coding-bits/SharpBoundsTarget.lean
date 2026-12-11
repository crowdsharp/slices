import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Superdense coding classical bit capacity `Real.log 4 / Real.log 2 = 2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℝ := 4
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ Real.log n / Real.log 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  have h2 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  norm_num [target_pred, h4, Real.log_div, h2] <;> field_simp
end SharpBounds

#print axioms SharpBounds.target_bound
