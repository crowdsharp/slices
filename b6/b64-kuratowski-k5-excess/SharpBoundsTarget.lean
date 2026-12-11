import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- K₅ non-planarity edge excess `choose 5 2 - (3*5 - 6) ≥ C` (`C = 1`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let V : ℕ := 5
  C ≤ (Nat.choose V 2 : ℝ) - (3 * (V : ℝ) - 6)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  norm_num [target_pred,Nat.choose]
end SharpBounds

#print axioms SharpBounds.target_bound
