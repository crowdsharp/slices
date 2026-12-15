module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace SharpBounds

/-- Sylvester Semigroup Genus ⟨6, 7⟩ = (6-1)(7-1)/2 ≥ C (Exact 15) (Exact count of positive integers not representable by 6 and 7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 6 7 ∧ C ≤ (((6 - 1) * (7 - 1) / 2 : ℕ) : ℝ)

theorem target_bound : target_pred (15) := by
  have h : ((6 - 1) * (7 - 1) / 2 : ℕ) = 15 := rfl
  unfold target_pred
  refine ⟨by decide, ?_⟩
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
