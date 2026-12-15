module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SharpBounds

/-- Zarankiewicz Crossing Bound Z(5, 8) for K_{5,8} ≤ C (Exact 48) (Zarankiewicz bipartite crossing number upper bound for K_{5,8}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((5 / 2) * ((5 - 1) / 2) * (8 / 2) * ((8 - 1) / 2) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (48) := by
  have h : ((5 / 2) * ((5 - 1) / 2) * (8 / 2) * ((8 - 1) / 2) : ℕ) = 48 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
