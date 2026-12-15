import W10GrussBox10x12Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10GrussBox10x12Dag.BoxZeroToUpperVarianceQuarterWitness


theorem box_var_quarter_ok : W10GrussBox10x12Dag.Specs.BoxZeroToUpperVarianceQuarterWitnessSpec := by
  intro n w x L _ hx hw
  let μ := ∑ i : Fin n, w i * x i
  have hm : (∑ i : Fin n, w i * x i ^ 2) ≤ L * μ := by
    unfold μ
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hx i
    have h := mul_nonneg hi.2.1 (sub_nonneg.mpr hi.2.2)
    have hh : x i ^ 2 ≤ L * x i := by nlinarith only [h]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hh hi.1
  change (∑ i : Fin n, w i * (x i - μ) ^ 2) ≤ L ^ 2 / 4
  have expand (i : Fin n) :
      w i * (x i - μ) ^ 2 = w i * x i ^ 2 - (2 * μ) * (w i * x i) + μ ^ 2 * w i := by
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  change (∑ i : Fin n, w i * x i ^ 2) - 2 * μ * μ + μ ^ 2 * 1 ≤ L ^ 2 / 4
  nlinarith only [hm, sq_nonneg (L - 2 * μ)]

end W10GrussBox10x12Dag.BoxZeroToUpperVarianceQuarterWitness
