import BhatiaDavisSamuelsonDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace BhatiaDavisSamuelsonDag.BhatiaDavisVarianceEnvelopeWitness


theorem bhatia_davis_var_ok : BhatiaDavisSamuelsonDag.Specs.BhatiaDavisVarianceEnvelopeWitnessSpec := by
  intro n p X m M h hsum μ
  have hnon : 0 ≤ ∑ i, p i * ((M - X i) * (X i - m)) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (h i).1 (mul_nonneg (sub_nonneg.2 (h i).2.2) (sub_nonneg.2 (h i).2.1))
  calc
    _ ≤ (∑ i, p i * (X i - μ) ^ 2) + ∑ i, p i * ((M - X i) * (X i - m)) :=
      le_add_of_nonneg_right hnon
    _ = ∑ i, ((M + m - 2 * μ) * (p i * X i) + p i * (μ ^ 2 - M * m)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = (M + m - 2 * μ) * μ + (μ ^ 2 - M * m) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
    _ = _ := by ring

end BhatiaDavisSamuelsonDag.BhatiaDavisVarianceEnvelopeWitness
