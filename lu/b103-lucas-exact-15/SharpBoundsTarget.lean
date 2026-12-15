module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Exact Lucas Number L_{15} = F_{14} + F_{16} ≥ C (Exact 1364) (Exact 15-th Lucas number via Nat.fib). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.fib (15 - 1) + Nat.fib (15 + 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (1364) := by
  have h : Nat.fib (15 - 1) + Nat.fib (15 + 1) = 1364 := rfl
  unfold target_pred
  rw [h] <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
