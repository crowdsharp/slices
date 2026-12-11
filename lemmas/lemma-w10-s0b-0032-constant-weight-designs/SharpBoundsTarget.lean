import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0032-constant-weight-designs`) feeding `summit-constant-weight-designs` (Constant-Weight Codes & Steiner Systems A(n, d, w)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (33, 2)) -/
def w10_s0b_0032_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((33 : ℝ) * u i - (2 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((33 : ℝ) * u i + (2 : ℝ) * v i) * |(33 : ℝ) * u i - (2 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0032_spec := by
  intro n u v huv
  apply Finset.sum_le_sum
  intro i hi
  have hu := (huv i).1
  have hv := (huv i).2
  have hab : |33*u i - 2*v i| ≤ 33*u i + 2*v i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |33*u i - 2*v i| * |33*u i - 2*v i| := by rw [← pow_two, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
