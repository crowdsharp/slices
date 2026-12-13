import HilbertTenthRatDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace HilbertTenthRatDag.SumOfSquaresConjunctionMergerAdapter


theorem sos_conj_merger_h10q_ok : HilbertTenthRatDag.Specs.SumOfSquaresConjunctionMergerAdapterSpec := by
  intro m r F
  refine ⟨∑ j, (F j)^2, ?_⟩
  intro v
  simp only [MvPolynomial.eval_map]
  let φ : MvPolynomial (Fin (m+1)) ℤ →+* ℚ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℚ) v
  change (∀ j, φ (F j) = 0) ↔ φ (∑ j, (F j)^2) = 0
  rw [map_sum]
  simp_rw [map_pow]
  simpa only [Finset.mem_univ, true_implies] using (Finset.sum_sq_eq_zero_iff Finset.univ
    (fun j => φ (F j))).symm

end HilbertTenthRatDag.SumOfSquaresConjunctionMergerAdapter
