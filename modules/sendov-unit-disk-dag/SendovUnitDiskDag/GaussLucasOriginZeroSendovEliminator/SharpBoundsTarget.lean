import SendovUnitDiskDag.Specs
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Normed.Module.Convex

open scoped Classical

namespace SendovUnitDiskDag.GaussLucasOriginZeroSendovEliminator

open Polynomial
open scoped Polynomial

theorem gauss_lucas_origin_sendov_ok : SendovUnitDiskDag.Specs.GaussLucasOriginZeroSendovEliminatorSpec := by
  intro n z w hn hz hder r
  let P : ℂ[X] := ∏ j : Fin n, (X - C (z j))
  have hdeg : P.natDegree = n := by
    unfold P
    rw [Polynomial.natDegree_prod_of_monic]
    · simp
    · intro i _
      exact Polynomial.monic_X_sub_C (z i)
  have hpos : 0 < P.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)
  have hroot : P.derivative.eval (w r) = 0 := by
    have h := hder (w r)
    have hzprod : (∏ i : Fin (n - 1), (w r - w i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
    rw [hzprod, mul_zero] at h
    unfold P
    rw [Polynomial.derivative_prod_finset]
    simp only [Polynomial.derivative_X_sub_C, mul_one]
    change Polynomial.evalRingHom (w r) (∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (X - C (z i))) = 0
    rw [map_sum]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using h
  have hmem : w r ∈ P.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval]
    exact ⟨Polynomial.derivative_ne_zero.mpr (by rw [hdeg]; omega), hroot⟩
  have hcontain : P.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro u hu
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval] at hu
    have e := hu.2
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff] at e
    obtain ⟨i, _, he⟩ := e
    rw [sub_eq_zero.mp he]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz i
  have hball := convexHull_min hcontain (convex_closedBall (0 : ℂ) 1)
    (Polynomial.rootSet_derivative_subset_convexHull_rootSet hpos hmem)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hball

end SendovUnitDiskDag.GaussLucasOriginZeroSendovEliminator
