import BulowKlempererDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace BulowKlempererDag.ZeroMeanConvexMaxLowerWitness


theorem zero_mean_convex_max_ok : BulowKlempererDag.Specs.ZeroMeanConvexMaxLowerWitnessSpec := by
  intro m φ p M hp hsum hmean
  apply max_le
  · rw [← hmean]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_max_right M (φ i)) (hp i)
  · calc
      M = (∑ i : Fin m, p i) * M := by rw [hsum, one_mul]
      _ = ∑ i : Fin m, p i * M := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin m, p i * max M (φ i) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_max_left M (φ i)) (hp i)

end BulowKlempererDag.ZeroMeanConvexMaxLowerWitness
