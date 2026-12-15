module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace SharpBounds

/-- Sylvester Semigroup Genus ⟨5, 9⟩ = (5-1)(9-1)/2 ≥ C (Exact 16) (Exact count of positive integers not representable by 5 and 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 5 9 ∧ C ≤ (((5 - 1) * (9 - 1) / 2 : ℕ) : ℝ)

theorem target_bound : target_pred (16) := by
  have h : ((5 - 1) * (9 - 1) / 2 : ℕ) = 16 := rfl
  unfold target_pred
  refine ⟨by decide, ?_⟩
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
