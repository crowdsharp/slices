import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-115-3-random-matrix-bai-yin-non-asympt`) feeding `summit-w12-random-matrix-bai-yin-non-asymptotic-extreme-singular-frontier` (Non-Asymptotic Heavy-Tailed Bai–Yin Extreme Singular-Value Constant Frontier):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 6/11) -/
def w12_new_115_3_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((6 : ℝ) / (11 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((6 : ℝ) / (11 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_115_3_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hij
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (sub_pos.mpr hij)).mp (h j i))
  have hc := hm.sum_mul_sum_le_card_mul_sum
  rw [Fintype.card_fin] at hc
  exact mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (6 : ℝ) / 11)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
