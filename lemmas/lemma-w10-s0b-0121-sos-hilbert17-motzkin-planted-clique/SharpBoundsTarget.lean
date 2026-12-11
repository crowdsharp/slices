import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0121-sos-hilbert17-motzkin-planted-clique`) feeding `summit-sos-hilbert17-motzkin-planted-clique` (Sum-of-Squares (SOS), Hilbert's 17th Problem, Motzkin & Planted Clique Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (40, 4)) -/
def w10_s0b_0121_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((40 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((40 : ℝ) * u i + (4 : ℝ) * v i) * |(40 : ℝ) * u i - (4 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0121_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i hi
  have hu : 0 ≤ (40:ℝ)*u i := mul_nonneg (by norm_num) (h i).1
  have hv : 0 ≤ (4:ℝ)*v i := mul_nonneg (by norm_num) (h i).2
  rw [← sq_abs, pow_two]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
