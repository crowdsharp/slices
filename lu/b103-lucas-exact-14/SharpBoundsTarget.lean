module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Exact Lucas Number L_{14} = F_{13} + F_{15} ≥ C (Exact 843) (Exact 14-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (14 - 1) + Nat.fib (14 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (843) := by
  have h : Nat.fib (14 - 1) + Nat.fib (14 + 1) = 843 := rfl
  unfold target_pred
  rw [h] <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
