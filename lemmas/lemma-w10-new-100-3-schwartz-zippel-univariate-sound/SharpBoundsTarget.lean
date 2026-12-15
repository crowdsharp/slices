import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-100-3-schwartz-zippel-univariate-sound`) feeding `summit-w10-schwartz-zippel-univariate-soundness-deg-10` (Univariate Schwartz–Zippel Polynomial Zero-Testing Soundness Theorem (Degree ≤ 10)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (38, 22)) -/
def w10_new_100_3_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((38 : ℝ) * u i - (22 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((38 : ℝ) * u i + (22 : ℝ) * v i) * |(38 : ℝ) * u i - (22 : ℝ) * v i|)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_100_3_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ (38 : ℝ) * u i := by have := (h i).1; positivity
  have hv : 0 ≤ (22 : ℝ) * v i := by have := (h i).2; positivity
  have hb : |(38 : ℝ) * u i - (22 : ℝ) * v i| ≤ (38 : ℝ) * u i + (22 : ℝ) * v i := by
    rw [abs_le]
    constructor <;> linarith only [hu,hv]
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
