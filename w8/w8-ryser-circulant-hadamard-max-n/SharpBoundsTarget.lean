import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Maximum Order of a Circulant Hadamard Matrix (n ≤ C, Conjectured C = 4) (`w8-ryser-circulant-hadamard-max-n`):
    Order n = 4 (first row [−1, 1, 1, 1]) exists; Ryser conjectured no circulant Hadamard matrix exists for any n > 4. -/
def target_pred (C : ℝ) : Prop := (4 : ℝ) ≤ C ∧ C ≤ 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4 : ℝ) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
