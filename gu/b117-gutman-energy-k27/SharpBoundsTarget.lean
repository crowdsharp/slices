module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Gutman Spectral Graph Energy E(K_{27}) = 2(27-1) ≥ C (Exact 52) (Sum of absolute adjacency eigenvalues of K_27 (with McClelland √(2nm) check)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 * (27 - 1) : ℕ) : ℝ) ∧ ((2 * (27 - 1) : ℕ) : ℝ) ≤ Real.sqrt (2 * (27 : ℝ) * (Nat.choose 27 2 : ℝ))

theorem target_bound : target_pred (52) := by
  have hEdges : Nat.choose 27 2 = 351 := rfl
  unfold target_pred
  constructor
  · norm_num
  · apply Real.le_sqrt_of_sq_le
    rw [hEdges]
    norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
