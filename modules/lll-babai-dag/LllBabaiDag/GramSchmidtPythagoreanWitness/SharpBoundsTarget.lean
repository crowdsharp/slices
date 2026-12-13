import LllBabaiDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace LllBabaiDag.GramSchmidtPythagoreanWitness


theorem gram_schmidt_pythagorean_ok : LllBabaiDag.Specs.GramSchmidtPythagoreanWitnessSpec := by
  classical
  intro n b coeff m hortho
  have hsum :
      (∑ c : Fin n, (∑ j : Fin n, coeff j * b j c) ^ 2) =
      ∑ i : Fin n, (coeff i) ^ 2 * (∑ c : Fin n, (b i c) ^ 2) := by
    calc
      _ = ∑ c : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          coeff i * coeff j * (b i c * b j c) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [pow_two, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i : Fin n, ∑ j : Fin n, coeff i * coeff j * (∑ c : Fin n, b i c * b j c) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · simp only [pow_two]
        · intro j _ hji
          simp [hortho i j hji.symm]
        · simp
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun c _ => sq_nonneg _)) (Finset.mem_univ m)

end LllBabaiDag.GramSchmidtPythagoreanWitness
