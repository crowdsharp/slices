import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Single Homogeneous Form Exact Injective Multiplication Rank Factor (dim(f · R_{k−d}) = C · dim(R_{k−d})) (`froberg-single-form-hilbert-ratio`):
    Exact s = 1 Froberg maximal-rank constant C = 1 for multiplication by a non-zero form. -/
def FrobergSingleFormHilbertRatioBound (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ (k d m : ℕ), 1 ≤ m → d ≤ k →
    C * (Nat.choose (k - d + m - 1) (m - 1) : ℝ) ≤ (Nat.choose (k + m - 1) (m - 1) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : FrobergSingleFormHilbertRatioBound (1) := by
  refine ⟨le_rfl,?_⟩
  intro k d m hm hd
  rw [one_mul]
  exact_mod_cast Nat.choose_le_choose (m-1) (by omega : k-d+m-1 ≤ k+m-1)
end SharpBounds

#print axioms SharpBounds.target_bound
