import W11PetrovPzM7Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11PetrovPzM7Dag.ShiftedHalfMeanPositiveTailLowerWitness

theorem shifted_half_tail_ok : W11PetrovPzM7Dag.Specs.ShiftedHalfMeanPositiveTailLowerWitnessSpec := by
  intro n w x hw hmass hmean
  have hfull : (∑ i : Fin n, w i * (x i - ((1 : ℝ) / 2))) = 1 / 2 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hmass]
    norm_num
  calc
    (1 : ℝ) / 2 = ∑ i : Fin n, w i * (x i - ((1 : ℝ) / 2)) := hfull.symm
    _ ≤ _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : ((1 : ℝ) / 2) < x i
      · simp only [ite_eq_left hi, le_rfl]
      · rw [ite_eq_right hi]
        exact mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.mpr (le_of_not_gt hi))

#print axioms shifted_half_tail_ok

end W11PetrovPzM7Dag.ShiftedHalfMeanPositiveTailLowerWitness
