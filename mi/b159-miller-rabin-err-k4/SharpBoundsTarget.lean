import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Miller–Rabin 4-Round Error Ceiling 4^{-4} (k = 4 rounds). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((1 : ℝ) / 4) ^ 4 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/256) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
