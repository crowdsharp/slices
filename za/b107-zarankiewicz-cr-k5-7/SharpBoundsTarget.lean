module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SharpBounds

/-- Zarankiewicz Crossing Bound Z(5, 7) for K_{5,7} ≤ C (Exact 36) (Zarankiewicz bipartite crossing number upper bound for K_{5,7}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((5 / 2) * ((5 - 1) / 2) * (7 / 2) * ((7 - 1) / 2) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (36) := by
  have h : ((5 / 2) * ((5 - 1) / 2) * (7 / 2) * ((7 - 1) / 2) : ℕ) = 36 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
