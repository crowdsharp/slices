module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Gutman Spectral Graph Energy E(K_{21}) = 2(21-1) ≥ C (Exact 40) (Sum of absolute adjacency eigenvalues of K_21 (with McClelland √(2nm) check)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 * (21 - 1) : ℕ) : ℝ) ∧ ((2 * (21 - 1) : ℕ) : ℝ) ≤ Real.sqrt (2 * (21 : ℝ) * (Nat.choose 21 2 : ℝ))

theorem target_bound : target_pred (40) := by
  have hEdges : Nat.choose 21 2 = 210 := rfl
  unfold target_pred
  constructor
  · norm_num
  · apply Real.le_sqrt_of_sq_le
    rw [hEdges]
    norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
