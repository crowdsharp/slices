import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0947-w16-hamming-q16-t2-asymp`) feeding `summit-w16-hamming-q16-t2-asymp` (16-ary Hamming Ball V_16(n, 2) Asymptotic Horizon Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (5, 2)) -/
def w10_s0b_0947_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((5 : ℝ) * u i - (2 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((5 : ℝ) * u i + (2 : ℝ) * v i) * |(5 : ℝ) * u i - (2 : ℝ) * v i|)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas



/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0032-constant-weight-designs`) feeding `summit-constant-weight-designs` (Constant-Weight Codes & Steiner Systems A(n, d, w)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (5, 2)) -/
def w10_s0b_0032_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((5 : ℝ) * u i - (2 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((5 : ℝ) * u i + (2 : ℝ) * v i) * |(5 : ℝ) * u i - (2 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0947_spec := by
  intro n u v huv
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ 5 * u i := mul_nonneg (Nat.cast_nonneg 5) (huv i).1
  have hv : 0 ≤ 2 * v i := mul_nonneg (Nat.cast_nonneg 2) (huv i).2
  have hab : |5*u i - 2*v i| ≤ 5*u i + 2*v i := by
    simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hu, abs_of_nonneg hv] using
      abs_add_le (5 * u i) (-(2 * v i))
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)



end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
