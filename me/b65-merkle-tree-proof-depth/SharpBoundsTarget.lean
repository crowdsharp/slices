import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Binary Merkle proof height for `2^20` leaves: `Real.log (2^20) / Real.log 2 ≤ C` (`C = 20`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℕ := 20
  (∑ j ∈ Finset.range 6, (1 : ℕ)) = 6 ∧
  (Real.log ((2 : ℝ) ^ d) / Real.log 2 ≤ C)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (20 : ℝ) := by
  unfold target_pred
  dsimp only
  refine ⟨by simp,?_⟩
  have h := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [Real.log_pow]
  field_simp [h]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
