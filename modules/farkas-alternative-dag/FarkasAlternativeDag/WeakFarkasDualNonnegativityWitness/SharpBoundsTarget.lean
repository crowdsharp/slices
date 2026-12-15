import FarkasAlternativeDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace FarkasAlternativeDag.WeakFarkasDualNonnegativityWitness


theorem weak_farkas_nonneg_ok : FarkasAlternativeDag.Specs.WeakFarkasDualNonnegativityWitnessSpec := by
  intro m n A b y x hnon hAx hdual
  have h : (∑ i, b i * y i) = ∑ j, x j * (∑ i, A i j * y i) := by
    simp only [← hAx, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl (fun i _ => by ac_rfl)
  rw [h]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hnon j) (hdual j)

end FarkasAlternativeDag.WeakFarkasDualNonnegativityWitness
