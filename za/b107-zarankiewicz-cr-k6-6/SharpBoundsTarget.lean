module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SharpBounds

/-- Zarankiewicz Crossing Bound Z(6, 6) for K_{6,6} ≤ C (Exact 36) (Zarankiewicz bipartite crossing number upper bound for K_{6,6}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (((6 / 2) * ((6 - 1) / 2) * (6 / 2) * ((6 - 1) / 2) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (36) := by
  have h : ((6 / 2) * ((6 - 1) / 2) * (6 / 2) * ((6 - 1) / 2) : ℕ) = 36 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
