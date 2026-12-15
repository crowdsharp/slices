import EckartYoungSvdDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace EckartYoungSvdDag.OrthogonalProjectionFrobeniusLowerWitness


theorem orth_proj_frob_lower_ok : EckartYoungSvdDag.Specs.OrthogonalProjectionFrobeniusLowerWitnessSpec := by
  classical
  intro n k σ U V hU
  have gram (v : Fin k → ℝ) :
      (∑ i : Fin n, (∑ r : Fin k, U i r * v r) ^ 2) = ∑ r : Fin k, (v r) ^ 2 := by
    simp only [pow_two, Finset.sum_mul_sum]
    calc
      _ = ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin n, (U i r * U i s) * (v r * v s) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp [← Finset.sum_mul, hU, ite_mul]
  have column (j : Fin n) :
      (σ j) ^ 2 * (1 - ∑ r : Fin k, (U j r) ^ 2) ≤
        ∑ i : Fin n, ((if i = j then σ i else 0) - ∑ r : Fin k, U i r * V j r) ^ 2 := by
    let a (i : Fin n) := ∑ r : Fin k, U i r * V j r
    let z (i : Fin n) := if i = j then σ i else 0
    have hs : (∑ i : Fin n, z i ^ 2) = (σ j) ^ 2 := by
      simp [z, apply_ite (fun x : ℝ => x ^ 2)]
    have hza : (∑ i : Fin n, z i * a i) = σ j * a j := by
      simp [z, ite_mul]
    have hright : (∑ i : Fin n, (z i - a i) ^ 2) =
        (σ j) ^ 2 - 2 * (σ j * a j) + ∑ r : Fin k, (V j r) ^ 2 := by
      have expand (i : Fin n) : (z i - a i) ^ 2 = z i ^ 2 - 2 * (z i * a i) + a i ^ 2 := by
        ring
      simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hs, hza, show (∑ i : Fin n, a i ^ 2) = ∑ r : Fin k, (V j r) ^ 2 from gram (V j)]
    have hleft : (∑ r : Fin k, (V j r - σ j * U j r) ^ 2) =
        (∑ r : Fin k, (V j r) ^ 2) - (2 * σ j) * a j + (σ j) ^ 2 * (∑ r : Fin k, (U j r) ^ 2) := by
      have expand (r : Fin k) : (V j r - σ j * U j r) ^ 2 =
          (V j r) ^ 2 - (2 * σ j) * (U j r * V j r) + (σ j) ^ 2 * (U j r) ^ 2 := by
        ring
      simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a]
    change _ ≤ ∑ i : Fin n, (z i - a i) ^ 2
    calc
      _ ≤ (σ j) ^ 2 * (1 - ∑ r : Fin k, (U j r) ^ 2) + ∑ r : Fin k, (V j r - σ j * U j r) ^ 2 :=
        le_add_of_nonneg_right (Finset.sum_nonneg (fun r _ => sq_nonneg _))
      _ = _ := by
        rw [hleft, hright]
        ring
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => column j)

end EckartYoungSvdDag.OrthogonalProjectionFrobeniusLowerWitness
