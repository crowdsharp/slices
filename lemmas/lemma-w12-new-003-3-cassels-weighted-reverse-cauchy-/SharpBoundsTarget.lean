import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-003-3-cassels-weighted-reverse-cauchy-`) feeding `summit-w12-cassels-weighted-reverse-cauchy-1-4` (Cassels All-n Weighted Multiplicative Reverse Cauchy–Schwarz Theorem on Ratio Cone [1, 4]):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 39/2) -/
def w12_new_003_3_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((39 : ℝ) / (2 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((39 : ℝ) / (2 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_new_003_3_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hij
    by_contra! hn
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr hij))
  simpa only [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left hm.sum_mul_sum_le_card_mul_sum
      (show 0 ≤ (39 : ℝ) / 2 by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
