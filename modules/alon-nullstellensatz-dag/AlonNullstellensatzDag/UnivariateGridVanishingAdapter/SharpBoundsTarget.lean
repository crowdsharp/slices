import AlonNullstellensatzDag.Specs
import Mathlib.Algebra.Polynomial.Roots

open scoped Classical

namespace AlonNullstellensatzDag.UnivariateGridVanishingAdapter


theorem univariate_grid_vanishing_ok : AlonNullstellensatzDag.Specs.UnivariateGridVanishingAdapterSpec := by
  classical
  intro d c T hcd hT
  let p : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (c k)
  have hc (m : ℕ) : p.coeff m =
      ∑ k ∈ Finset.range (d + 1), if k = m then c k else 0 := by
    dsimp only [p]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  have hp : p ≠ 0 := by
    intro hz
    have hd := hc d
    rw [hz, Polynomial.coeff_zero] at hd
    exact hcd (by simpa using hd.symm)
  have hdeg : p.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    rw [hc]
    exact Finset.sum_eq_zero fun k hk => ite_eq_right (by have := Finset.mem_range.mp hk; omega)
  by_contra! h
  have hroots : T.val ⊆ p.roots := by
    intro x hx
    apply (Polynomial.mem_roots hp).2
    change Polynomial.eval x p = 0
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact h x hx
  exact (not_lt_of_ge ((Polynomial.card_le_degree_of_subset_roots hroots).trans hdeg)) hT

end AlonNullstellensatzDag.UnivariateGridVanishingAdapter
