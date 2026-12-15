import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1056-aanderaa-karp-rosenberg-evasiveness`) feeding `summit-aanderaa-karp-rosenberg-evasiveness` (Aanderaa–Karp–Rosenberg Monotone Graph-Property Evasiveness Conjecture (D(P) = C(n, 2))):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (32, 4)) -/
def w10_s0b_1056_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((32 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((32 : ℝ) * u i + (4 : ℝ) * v i) * |(32 : ℝ) * u i - (4 : ℝ) * v i|)

theorem target_lemma : w10_s0b_1056_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hu, hv⟩ := h i
  have habs : |(32 : ℝ) * u i - (4 : ℝ) * v i| ≤ 32 * u i + 4 * v i := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

#print axioms target_lemma
end CrowdSharp.Lemmas
