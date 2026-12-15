import HouseholderQrDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace HouseholderQrDag.SignedHouseholderVectorWitness
open HouseholderQrDag.Specs
theorem signed_householder_vector_ok : SignedHouseholderVectorWitnessSpec := by
  intro n hn x hx
  let o : Fin n := ⟨0, by omega⟩
  let Q := ∑ i : Fin n, (x i) ^ 2
  have hQ : 0 < Q := by
    obtain ⟨i, hi⟩ := hx
    exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  let α := if 0 ≤ x o then Real.sqrt Q else -Real.sqrt Q
  have hα : α ^ 2 = Q := by
    by_cases h : 0 ≤ x o <;> simp [α, h, Real.sq_sqrt hQ.le]
  have hsign : 0 ≤ α * x o := by
    by_cases h : 0 ≤ x o
    · simpa [α, h] using mul_nonneg (Real.sqrt_nonneg Q) h
    · simpa [α, h] using mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (Real.sqrt_nonneg Q)) (le_of_not_ge h)
  let bump := fun i : Fin n => if i = o then α else 0
  let v := fun i : Fin n => x i + bump i
  have hdot : (∑ i : Fin n, bump i * x i) = α * x o := by
    simp [bump, ite_mul]
  have hsq : (∑ i : Fin n, (bump i) ^ 2) = α ^ 2 := by
    simp [bump, apply_ite (fun t : ℝ => t ^ 2)]
  have hvx : (∑ i : Fin n, v i * x i) = Q + α * x o := by
    simp [v, add_mul, ← pow_two, Finset.sum_add_distrib, hdot, Q]
  have hvv : (∑ i : Fin n, (v i) ^ 2) = 2 * (Q + α * x o) := by
    calc
      _ = ∑ i : Fin n, ((x i) ^ 2 + 2 * (bump i * x i) + (bump i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [v]
        ring
      _ = Q + 2 * (α * x o) + α ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hdot, hsq]
      _ = _ := by rw [hα]; ring
  have hvv' : (∑ i : Fin n, (v i) ^ 2) ≠ 0 := by
    rw [hvv]
    linarith
  refine ⟨v, hvv', fun i hi => ?_⟩
  have hio : i ≠ o := by
    intro e
    subst i
    exact (Nat.lt_irrefl 0) hi
  unfold householderApply
  rw [hvx, hvv, div_self (by linarith : 2 * (Q + α * x o) ≠ 0)]
  simp [v, bump, hio]
#print axioms signed_householder_vector_ok
end HouseholderQrDag.SignedHouseholderVectorWitness
