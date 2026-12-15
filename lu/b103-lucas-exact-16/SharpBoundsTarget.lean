module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace SharpBounds

/-- Exact Lucas Number L_{16} = F_{15} + F_{17} ≥ C (Exact 2207) (Exact 16-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (16 - 1) + Nat.fib (16 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (2207) := by
  have h : Nat.fib (16 - 1) + Nat.fib (16 + 1) = 2207 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
