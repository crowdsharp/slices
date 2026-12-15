module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SharpBounds

/-- Zarankiewicz Crossing Bound Z(4, 6) for K_{4,6} ≤ C (Exact 12) (Zarankiewicz bipartite crossing number upper bound for K_{4,6}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((4 / 2) * ((4 - 1) / 2) * (6 / 2) * ((6 - 1) / 2) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (12) := by
  have h : ((4 / 2) * ((4 - 1) / 2) * (6 / 2) * ((6 - 1) / 2) : ℕ) = 12 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
