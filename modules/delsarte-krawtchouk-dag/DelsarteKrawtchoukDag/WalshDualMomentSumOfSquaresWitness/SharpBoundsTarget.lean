import DelsarteKrawtchoukDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace DelsarteKrawtchoukDag.WalshDualMomentSumOfSquaresWitness


theorem walsh_sos_nonneg_ok : DelsarteKrawtchoukDag.Specs.WalshDualMomentSumOfSquaresWitnessSpec := by
  intro n C KS
  let χ (S : Finset (Fin n)) (u : Fin n → Bool) : ℤ :=
    ∏ i ∈ S, if u i then -1 else 1
  change 0 ≤ ∑ u ∈ C, ∑ v ∈ C, ∑ S ∈ KS, χ S u * χ S v
  have hrow (u : Fin n → Bool) :
      (∑ v ∈ C, ∑ S ∈ KS, χ S u * χ S v) = ∑ S ∈ KS, ∑ v ∈ C, χ S u * χ S v :=
    Finset.sum_comm
  simp only [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro S _
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← pow_two]
  exact sq_nonneg _

end DelsarteKrawtchoukDag.WalshDualMomentSumOfSquaresWitness
