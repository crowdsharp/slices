import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hadamard matrix of order `12`:
    existence of `H : Fin 12 → Fin 12 → ℤ` with `±1` entries whose rows are pairwise orthogonal (`C ≤ 12`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (12 : ℝ) ∧
  ∃ H : Fin 12 → Fin 12 → ℤ,
    (∀ i j : Fin 12, H i j = 1 ∨ H i j = -1) ∧
    (∀ i j : Fin 12, i ≠ j → (∑ k : Fin 12, H i k * H j k) = 0)

end SharpBounds

namespace SharpBounds
private def H : Fin 12 → Fin 12 → ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![-1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1], ![-1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1], ![-1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1], ![-1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1], ![-1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1], ![-1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1], ![-1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1], ![-1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1], ![-1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1], ![-1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1], ![-1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1]]

theorem target_bound : target_pred (12) := by
  refine ⟨by norm_num,H,by decide,?_⟩
  decide
end SharpBounds

#print axioms SharpBounds.target_bound
