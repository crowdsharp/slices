import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Bipartite K_{n,n} Hyper-Wiener WW(K_{n,n}) at n = 38 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((38 : ℝ) ^ 2) - 3 * (38 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (5662 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
