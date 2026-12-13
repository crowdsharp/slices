import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Complete Bipartite K_{n,n} Hyper-Wiener WW(K_{n,n}) at n = 20 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((20 : ℝ) ^ 2) - 3 * (20 : ℝ))

end SharpBounds

namespace SharpBounds
/-- Across the parts there are n² pairs at distance one. Within the parts
there are n(n−1) pairs at distance two. -/
theorem bipartite_distance_pair_formula (n : ℝ) :
    n^2 + 3 * n * (n - 1) = 4 * n^2 - 3 * n := by ring

private theorem exact_index : 4 * ((20 : ℝ)^2) - 3 * (20 : ℝ) = (1540 : ℝ) := by norm_num

theorem target_bound : target_pred (1540 : ℝ) := by
  unfold target_pred
  rw [exact_index]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (1540 : ℝ) := by
  simpa only [target_pred, exact_index] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.bipartite_distance_pair_formula
