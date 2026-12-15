module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace SharpBounds

/-- Exact Lucas Number L_{18} = F_{17} + F_{19} ≥ C (Exact 5778) (Exact 18-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (18 - 1) + Nat.fib (18 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (5778) := by
  have h : Nat.fib (18 - 1) + Nat.fib (18 + 1) = 5778 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
