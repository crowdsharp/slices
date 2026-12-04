import TwinBrunSieve.RationalLogCertificates

namespace TwinBrunSieve
open scoped BigOperators

theorem primeCutoff_sum_eq_filter (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ primeCutoff N, f (p : ℕ)) =
      ∑ n ∈ (Finset.range (N+1)).filter Nat.Prime, f n := by
  exact Finset.sum_subtype_eq_sum_filter f

end TwinBrunSieve
