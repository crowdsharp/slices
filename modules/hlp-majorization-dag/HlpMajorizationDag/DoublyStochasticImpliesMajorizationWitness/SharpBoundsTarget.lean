import HlpMajorizationDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

open scoped Classical

namespace HlpMajorizationDag.DoublyStochasticImpliesMajorizationWitness


theorem ds_implies_majorization_ok : HlpMajorizationDag.Specs.DoublyStochasticImpliesMajorizationWitnessSpec := by
  classical
  intro n x y M hmono hnonneg hrow hcol hmul
  constructor
  · simp_rw [hmul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
  · intro k
    let S := Finset.univ.filter (fun i : Fin n => i ≤ k)
    let c (j : Fin n) := ∑ i ∈ S, M i j
    have hCx : (∑ i ∈ S, x i) = ∑ j : Fin n, c j * y j := by
      simp_rw [hmul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, c]
    have hC : (∑ j : Fin n, c j) = (S.card : ℝ) := by
      unfold c
      rw [Finset.sum_comm]
      simp [hrow]
    have h0 (j : Fin n) : 0 ≤ c j := Finset.sum_nonneg (fun i _ => hnonneg i j)
    have h1 (j : Fin n) : c j ≤ 1 := by
      rw [← hcol j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hnonneg i j)
    have hpoint (j : Fin n) : c j * (y j - y k) ≤ if j ∈ S then y j - y k else 0 := by
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (h1 j) (sub_nonneg.mpr ((hmono j k (Finset.mem_filter.mp hj).2).2))
      · rw [ite_eq_right hj]
        have hkj : k ≤ j := le_of_lt (lt_of_not_ge (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        exact mul_nonpos_of_nonneg_of_nonpos (h0 j) (sub_nonpos.mpr (hmono k j hkj).2)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
    rw [← Finset.sum_filter] at h
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hC, Finset.sum_const, nsmul_eq_mul] at h
    change (∑ i ∈ S, x i) ≤ ∑ i ∈ S, y i
    rw [hCx]
    linarith only [h]

end HlpMajorizationDag.DoublyStochasticImpliesMajorizationWitness
