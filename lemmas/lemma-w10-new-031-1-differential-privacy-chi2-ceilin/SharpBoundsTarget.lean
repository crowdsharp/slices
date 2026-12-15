import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-031-1-differential-privacy-chi2-ceilin`) feeding `summit-w10-differential-privacy-chi2-ceiling-ratio-2` (Exact Pure Differential Privacy χ²-Divergence Theorem at Likelihood Ratio e^ε = 2):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (34, 17)) -/
def w10_new_031_1_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((34 : ℝ) * u i - (17 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((34 : ℝ) * u i + (17 : ℝ) * v i) * |(34 : ℝ) * u i - (17 : ℝ) * v i|)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_031_1_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ (34 : ℝ) * u i := mul_nonneg (by norm_num) (h i).1
  have hv : 0 ≤ (17 : ℝ) * v i := mul_nonneg (by norm_num) (h i).2
  have hab : |(34 : ℝ) * u i - (17 : ℝ) * v i| ≤ (34 : ℝ) * u i + (17 : ℝ) * v i :=
    abs_le.mpr ⟨by linarith only [hu], by linarith only [hv]⟩
  calc
    _ = |(34 : ℝ) * u i - (17 : ℝ) * v i| * |(34 : ℝ) * u i - (17 : ℝ) * v i| := by
      rw [← pow_two, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
