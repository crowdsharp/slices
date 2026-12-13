import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0659-hadamard-fischer-minkowski`) feeding `summit-hadamard-fischer-minkowski` (Hadamard–Fischer, Schur Product & Minkowski Determinant Bounds):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 4/18) -/
def w12_s0d_0659_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((4 : ℝ) / (18 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((4 : ℝ) / (18 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_s0d_0659_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hb
    by_contra! ha
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hb))
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa using hm.sum_mul_sum_le_card_mul_sum
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
