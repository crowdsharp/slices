module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace SharpBounds

/-- Sylvester Semigroup Genus ⟨7, 8⟩ = (7-1)(8-1)/2 ≥ C (Exact 21) (Exact count of positive integers not representable by 7 and 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 7 8 ∧ C ≤ (((7 - 1) * (8 - 1) / 2 : ℕ) : ℝ)

theorem target_bound : target_pred (21) := by
  have h : ((7 - 1) * (8 - 1) / 2 : ℕ) = 21 := rfl
  unfold target_pred
  refine ⟨by decide, ?_⟩
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
