import WassersteinDualityDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace WassersteinDualityDag.DiameterTransportDiagonalCapAdapter


theorem diam_transport_cap_ok : WassersteinDualityDag.Specs.DiameterTransportDiagonalCapAdapterSpec := by
  classical
  intro n D d π _ hdiag h hmass
  have row (i : Fin n) :
      (∑ j : Fin n, π i j * d i j) ≤ D * (∑ j : Fin n, π i j) - D * π i i := by
    have hsingle :
        (∑ j : Fin n, if j = i then D * π i j else 0) = D * π i i := by simp
    rw [← hsingle, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : j = i
    · subst j
      simp [hdiag]
    · rw [ite_eq_right hij, sub_zero, mul_comm D]
      exact mul_le_mul_of_nonneg_left (h i j).2.2 (h i j).1
  calc
    _ ≤ ∑ i : Fin n, (D * (∑ j : Fin n, π i j) - D * π i i) :=
      Finset.sum_le_sum (fun i _ => row i)
    _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, mul_sub]

end WassersteinDualityDag.DiameterTransportDiagonalCapAdapter
