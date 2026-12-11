import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Chebyshev Monotone Sum Covariance Identity & Inequality (`lemma-chebyshev-1d-monotone-covariance`): Expands 2m ∑ a_i b_i − 2(∑ a_i)(∑ b_i) as ∑_{i,j} (a_i − a_j)(b_i − b_j), which is termwise ≥ 0 whenever a and b are comonotonic. -/
def lemma_chebyshev_1d_monotone_covariance_spec : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ),
    (∀ i j : Fin m, i ≤ j → a i ≤ a j ∧ b i ≤ b j) →
    (∑ i : Fin m, a i) * (∑ i : Fin m, b i) ≤ (m : ℝ) * (∑ i : Fin m, a i * b i)

theorem target_lemma : lemma_chebyshev_1d_monotone_covariance_spec := by
  intro m a b h
  have ha : Monotone a := fun i j hij => (h i j hij).1
  have hb : Monotone b := fun i j hij => (h i j hij).2
  simpa using (ha.monovary hb).sum_mul_sum_le_card_mul_sum

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
