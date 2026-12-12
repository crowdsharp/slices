import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0635-hardy-hilbert-carleman`) feeding `summit-hardy-hilbert-carleman` (Sharp Discrete Hardy, Hilbert, Carleman & Wirtinger Constants):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 21/17) -/
def w12_s0d_0635_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((21 : ℝ) / (17 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((21 : ℝ) / (17 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0635_spec := by
  intro n a b h
  have hab : Monovary a b := by
    intro i j hij
    by_contra! hlt
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hij))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa using hab.sum_mul_sum_le_card_mul_sum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
