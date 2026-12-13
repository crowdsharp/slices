import W11PetrovPzM10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11PetrovPzM10Dag.ShiftedHalfMeanPositiveTailLowerWitness


theorem shifted_half_tail_ok : W11PetrovPzM10Dag.Specs.ShiftedHalfMeanPositiveTailLowerWitnessSpec := by
  intro n w x hw hmass hfirst
  have htotal : (∑ i : Fin n, w i * (x i - (1 : ℝ) / 2)) = (1 : ℝ) / 2 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hfirst, hmass]
    norm_num
  refine (le_of_eq htotal.symm).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonpos (f := fun i : Fin n => w i * (x i - (1 : ℝ) / 2)) (Finset.filter_subset (fun i : Fin n => (1 : ℝ) / 2 < x i) Finset.univ) ?_
  intro i hi hnot
  have hx : ¬ (1 : ℝ) / 2 < x i := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
  exact mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.mpr (le_of_not_gt hx))

end W11PetrovPzM10Dag.ShiftedHalfMeanPositiveTailLowerWitness
