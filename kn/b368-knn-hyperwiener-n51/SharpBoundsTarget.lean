import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Bipartite K_{n,n} Hyper-Wiener WW(K_{n,n}) at n = 51 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((51 : ℝ) ^ 2) - 3 * (51 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (10251 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
