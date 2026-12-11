import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Bipartite K_{n,n} First Zagreb M₁(K_{n,n}) at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 * ((19 : ℝ) ^ 3))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (13718) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
