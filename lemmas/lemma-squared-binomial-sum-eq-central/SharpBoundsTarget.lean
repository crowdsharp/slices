import Mathlib.Data.Nat.Choose.Vandermonde

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Lagrange Sum of Squared Binomial Coefficients (∑_{k=0}^n C(n, k)² = C(2n, n)) (`lemma-squared-binomial-sum-eq-central`): Proves that the sum of squares of row n of Pascal's triangle equals the central binomial coefficient C(2n, n). -/
def lemma_squared_binomial_sum_eq_central_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 = Nat.choose (2 * n) n

theorem target_lemma : lemma_squared_binomial_sum_eq_central_spec := by
  exact Nat.sum_range_choose_sq

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
