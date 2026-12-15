import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0958-w16-hamming-q5-t3-mid`) feeding `summit-w16-hamming-q5-t3-mid` (5-ary Hamming Ball V_5(n, 3) Mid-Scale Envelope Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (16, 2)) -/
def w10_s0b_0958_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((16 : ℝ) * u i - (2 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((16 : ℝ) * u i + (2 : ℝ) * v i) * |(16 : ℝ) * u i - (2 : ℝ) * v i|)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0958_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ (16 : ℝ) * u i := mul_nonneg (by norm_num) (h i).1
  have hv : 0 ≤ (2 : ℝ) * v i := mul_nonneg (by norm_num) (h i).2
  have hab : |(16 : ℝ) * u i - 2 * v i| ≤ 16 * u i + 2 * v i :=
    abs_le.mpr ⟨by linarith only [hu], by linarith only [hv]⟩
  calc
    _ = |(16 : ℝ) * u i - 2 * v i| * |16 * u i - 2 * v i| := by rw [← pow_two, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
