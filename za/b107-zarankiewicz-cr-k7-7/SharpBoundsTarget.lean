module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SharpBounds

/-- Zarankiewicz Crossing Bound Z(7, 7) for K_{7,7} ≤ C (Exact 81) (Zarankiewicz bipartite crossing number upper bound for K_{7,7}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((7 / 2) * ((7 - 1) / 2) * (7 / 2) * ((7 - 1) / 2) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (81) := by
  have h : ((7 / 2) * ((7 - 1) / 2) * (7 / 2) * ((7 - 1) / 2) : ℕ) = 81 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
