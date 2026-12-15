module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace SharpBounds

/-- Exact Lucas Number L_{19} = F_{18} + F_{20} ≥ C (Exact 9349) (Exact 19-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (19 - 1) + Nat.fib (19 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (9349) := by
  have h : Nat.fib (19 - 1) + Nat.fib (19 + 1) = 9349 := rfl
  unfold target_pred
  rw [h, Nat.cast_ofNat]

end SharpBounds

#print axioms SharpBounds.target_bound
