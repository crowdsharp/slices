import WassersteinDualityDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace WassersteinDualityDag.KantorovichWeakTransportWitness


theorem kantorovich_weak_ok : WassersteinDualityDag.Specs.KantorovichWeakTransportWitnessSpec := by
  intro n d P Q f π h hP hQ
  have left :
      (∑ i : Fin n, f i * P i) = ∑ i : Fin n, ∑ j : Fin n, π i j * f i := by
    simp only [mul_comm (π _ _) (f _), ← Finset.mul_sum, hP]
  have right :
      (∑ j : Fin n, f j * Q j) = ∑ i : Fin n, ∑ j : Fin n, π i j * f j := by
    rw [Finset.sum_comm]
    simp only [mul_comm (π _ _) (f _), ← Finset.mul_sum, hQ]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [left, right, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h i j).2) (h i j).1

end WassersteinDualityDag.KantorovichWeakTransportWitness
