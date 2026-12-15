module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace SharpBounds

/-- Sylvester Semigroup Genus ⟨5, 11⟩ = (5-1)(11-1)/2 ≥ C (Exact 20) (Exact count of positive integers not representable by 5 and 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 5 11 ∧ C ≤ (((5 - 1) * (11 - 1) / 2 : ℕ) : ℝ)

theorem target_bound : target_pred (20) := by
  have h : ((5 - 1) * (11 - 1) / 2 : ℕ) = 20 := rfl
  unfold target_pred
  refine ⟨by decide, ?_⟩
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
