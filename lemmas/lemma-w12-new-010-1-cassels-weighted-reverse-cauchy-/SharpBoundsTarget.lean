import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-010-1-cassels-weighted-reverse-cauchy-`) feeding `summit-w12-cassels-weighted-reverse-cauchy-1-11` (Cassels All-n Weighted Multiplicative Reverse Cauchy–Schwarz Theorem on Ratio Cone [1, 11]):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 17/3) -/
def w12_new_010_1_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((17 : ℝ) / (3 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((17 : ℝ) / (3 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_010_1_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hij
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (sub_pos.mpr hij)).mp (h j i))
  have hc := hm.sum_mul_sum_le_card_mul_sum
  rw [Fintype.card_fin] at hc
  exact mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (17 : ℝ) / 3)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
