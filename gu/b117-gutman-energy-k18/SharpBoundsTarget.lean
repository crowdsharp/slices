module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Gutman Spectral Graph Energy E(K_{18}) = 2(18-1) ≥ C (Exact 34) (Sum of absolute adjacency eigenvalues of K_18 (with McClelland √(2nm) check)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 * (18 - 1) : ℕ) : ℝ) ∧ ((2 * (18 - 1) : ℕ) : ℝ) ≤ Real.sqrt (2 * (18 : ℝ) * (Nat.choose 18 2 : ℝ))

theorem target_bound : target_pred (34) := by
  have hEdges : Nat.choose 18 2 = 153 := rfl
  unfold target_pred
  constructor
  · norm_num
  · apply Real.le_sqrt_of_sq_le
    rw [hEdges]
    norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
