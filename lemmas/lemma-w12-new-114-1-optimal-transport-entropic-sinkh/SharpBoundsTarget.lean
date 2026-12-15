import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-114-1-optimal-transport-entropic-sinkh`) feeding `summit-w12-optimal-transport-entropic-sinkhorn-sample-complexity-frontier` (Mena–Weed Entropic Optimal-Transport Dimension-Dependence Constant Frontier):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 42/10) -/
def w12_new_114_1_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((42 : ℝ) / (10 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((42 : ℝ) / (10 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w12_new_114_1_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hij
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (sub_pos.mpr hij)).mp (h j i))
  have hc := hm.sum_mul_sum_le_card_mul_sum
  rw [Fintype.card_fin] at hc
  exact mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (42 : ℝ) / 10)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
