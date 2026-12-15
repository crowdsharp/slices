module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Exact Lucas Number L_{13} = F_{12} + F_{14} ≥ C (Exact 521) (Exact 13-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (13 - 1) + Nat.fib (13 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (521) := by
  have h : Nat.fib (13 - 1) + Nat.fib (13 + 1) = 521 := rfl
  unfold target_pred
  rw [h] <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
