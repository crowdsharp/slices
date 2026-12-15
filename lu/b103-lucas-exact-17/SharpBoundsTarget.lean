module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace SharpBounds

/-- Exact Lucas Number L_{17} = F_{16} + F_{18} ≥ C (Exact 3571) (Exact 17-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (17 - 1) + Nat.fib (17 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (3571) := by
  have h : Nat.fib (17 - 1) + Nat.fib (17 + 1) = 3571 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
