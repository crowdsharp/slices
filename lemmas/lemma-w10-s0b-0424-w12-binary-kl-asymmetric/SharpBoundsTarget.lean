import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0424-w12-binary-kl-asymmetric`) feeding `summit-w12-binary-kl-asymmetric` (Asymmetric Binary KL Divergence D_KL(p ‖ 1/4) Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (15, 12)) -/
def w10_s0b_0424_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((15 : ℝ) * u i - (12 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((15 : ℝ) * u i + (12 : ℝ) * v i) * |(15 : ℝ) * u i - (12 : ℝ) * v i|)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0424_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hu, hv⟩ := h i
  have ha : |15 * u i - 12 * v i| ≤ 15 * u i + 12 * v i :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc
    (15 * u i - 12 * v i)^2 = |15 * u i - 12 * v i| * |15 * u i - 12 * v i| := by
      rw [← sq, sq_abs]
    _ ≤ (15 * u i + 12 * v i) * |15 * u i - 12 * v i| :=
      mul_le_mul_of_nonneg_right ha (abs_nonneg _)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
