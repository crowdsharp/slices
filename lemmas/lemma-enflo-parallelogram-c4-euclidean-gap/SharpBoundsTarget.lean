import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Enflo 4-Point Euclidean Short-Diagonal Inequality (‖x₀ − x₂‖₂² + ‖x₁ − x₃‖₂² ≤ ‖x₀ − x₁‖₂² + ‖x₁ − x₂‖₂² + ‖x₂ − x₃‖₂² + ‖x₃ − x₀‖₂²) (`lemma-enflo-parallelogram-c4-euclidean-gap`): Proves Euler's 4-point quadrilateral identity in ℝ^k: the sum of squared side lengths exceeds the sum of squared diagonal lengths by ‖x₀ − x₁ + x₂ − x₃‖₂² ≥ 0, forcing distortion ≥ √2 when embedding C₄ (sides 1, diagonals 2) into L₂! -/
def lemma_enflo_parallelogram_c4_euclidean_gap_spec : Prop :=
  ∀ {k : ℕ} (x0 x1 x2 x3 : Fin k → ℝ),
    (∑ i : Fin k, (x0 i - x2 i) ^ 2) + (∑ i : Fin k, (x1 i - x3 i) ^ 2) ≤
      (∑ i : Fin k, (x0 i - x1 i) ^ 2) + (∑ i : Fin k, (x1 i - x2 i) ^ 2) +
      (∑ i : Fin k, (x2 i - x3 i) ^ 2) + (∑ i : Fin k, (x3 i - x0 i) ^ 2)

theorem target_lemma : lemma_enflo_parallelogram_c4_euclidean_gap_spec := by
  intro k x0 x1 x2 x3
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith only [sq_nonneg (x0 i-x1 i+x2 i-x3 i)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
