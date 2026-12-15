module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SharpBounds

/-- Zarankiewicz Crossing Bound Z(4, 5) for K_{4,5} ≤ C (Exact 8) (Zarankiewicz bipartite crossing number upper bound for K_{4,5}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((4 / 2) * ((4 - 1) / 2) * (5 / 2) * ((5 - 1) / 2) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (8) := by
  have h : ((4 / 2) * ((4 - 1) / 2) * (5 / 2) * ((5 - 1) / 2) : ℕ) = 8 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
