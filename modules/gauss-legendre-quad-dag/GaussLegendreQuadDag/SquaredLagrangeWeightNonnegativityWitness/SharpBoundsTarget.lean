import GaussLegendreQuadDag.Specs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum

open scoped Classical

namespace GaussLegendreQuadDag.SquaredLagrangeWeightNonnegativityWitness


theorem sq_lagrange_w_nonneg_ok : GaussLegendreQuadDag.Specs.SquaredLagrangeWeightNonnegativityWitnessSpec := by
  classical
  intro n hn x w i hx hex
  let L := Lagrange.basis Finset.univ x i
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hd : L.natDegree = n - 1 := by
    simpa only [L, Finset.card_univ, Fintype.card_fin] using Lagrange.natDegree_basis hx.injOn hi
  have hd2 : (L ^ 2).natDegree ≤ 2 * n - 1 :=
    Polynomial.natDegree_pow_le.trans (by rw [hd]; omega)
  have hval (j : Fin n) : (L ^ 2).eval (x j) = if j = i then 1 else 0 := by
    rw [Polynomial.eval_pow]
    by_cases h : j = i
    · subst j
      simp [L, Lagrange.eval_basis_self hx.injOn hi]
    · simp [h, L, Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ j)]
  have h := hex (L ^ 2) hd2
  simp only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => by
    rw [Polynomial.eval_pow]
    exact sq_nonneg _)

end GaussLegendreQuadDag.SquaredLagrangeWeightNonnegativityWitness
