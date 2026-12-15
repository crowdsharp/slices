module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SharpBounds

/-- Zarankiewicz Crossing Bound Z(8, 8) for K_{8,8} ≤ C (Exact 144) (Zarankiewicz bipartite crossing number upper bound for K_{8,8}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((8 / 2) * ((8 - 1) / 2) * (8 / 2) * ((8 - 1) / 2) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (144) := by
  have h : ((8 / 2) * ((8 - 1) / 2) * (8 / 2) * ((8 - 1) / 2) : ℕ) = 144 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
