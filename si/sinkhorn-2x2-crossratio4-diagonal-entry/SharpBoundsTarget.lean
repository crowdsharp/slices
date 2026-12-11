import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2×2 Sinkhorn Limit Diagonal Entry for Cross-Ratio κ = (A₀₀ A₁₁)/(A₀₁ A₁₀) = 4 (P₀₀ = √4 / (√4 + 1) = C = 2/3) (`sinkhorn-2x2-crossratio4-diagonal-entry`):
    Exact Sinkhorn limit diagonal entry C = 2/3 for any 2x2 positive matrix of cross-ratio 4. -/
def Sinkhorn2x2Crossratio4DiagonalEntryBound (C : ℝ) : Prop :=
  C ≤ (2 / 3 : ℝ) ∧
  ∀ (A : Fin 2 → Fin 2 → ℝ) (u v : Fin 2 → ℝ),
    (∀ i j : Fin 2, 0 < A i j) →
    A 0 0 * A 1 1 = 4 * (A 0 1 * A 1 0) →
    (∀ i : Fin 2, 0 < u i ∧ 0 < v i) →
    (∀ i : Fin 2, ∑ j : Fin 2, u i * A i j * v j = 1) →
    (∀ j : Fin 2, ∑ i : Fin 2, u i * A i j * v j = 1) →
    C ≤ u 0 * A 0 0 * v 0

end SharpBounds

namespace SharpBounds
theorem target_bound : Sinkhorn2x2Crossratio4DiagonalEntryBound (2/3) := by
  refine ⟨le_rfl,?_⟩
  intro A u v hA hcross hp hr hc
  let P := fun i j => u i * A i j * v j
  have r (i : Fin 2) : P i 0 + P i 1 = 1 := by simpa [P,Fin.sum_univ_two] using hr i
  have c (j : Fin 2) : P 0 j + P 1 j = 1 := by simpa [P,Fin.sum_univ_two] using hc j
  have h₁ : P 1 1 = P 0 0 := by linarith [r 1,c 0]
  have h₂ : P 0 1 = 1-P 0 0 := by linarith [r 0]
  have h₃ : P 1 0 = 1-P 0 0 := by linarith [c 0]
  have pol : P 0 0 * P 1 1 = 4*(P 0 1 * P 1 0) := by
    dsimp [P]
    linear_combination (u 0*u 1*v 0*v 1)*hcross
  have hpos : 0 < P 0 0 := mul_pos (mul_pos (hp 0).1 (hA 0 0)) (hp 0).2
  have hpos' : 0 < P 0 1 := mul_pos (mul_pos (hp 0).1 (hA 0 1)) (hp 1).2
  rw [h₁,h₂,h₃] at pol
  have hz : (P 0 0 - 2*(1-P 0 0))*(P 0 0 + 2*(1-P 0 0))=0 := by nlinarith only [pol]
  have ht : P 0 0 + 2*(1-P 0 0) ≠ 0 := by linarith
  change 2/3 ≤ P 0 0
  linarith [(mul_eq_zero.mp hz).resolve_right ht]
end SharpBounds

#print axioms SharpBounds.target_bound
