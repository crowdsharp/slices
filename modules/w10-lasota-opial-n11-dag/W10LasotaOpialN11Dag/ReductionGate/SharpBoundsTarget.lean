import W10LasotaOpialN11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W10LasotaOpialN11Dag.ReductionGate


theorem reduction_gate_ok : W10LasotaOpialN11Dag.Specs.ReductionGateSpec := by
  intro prefixBound square ceiling x hx
  let d (j : ℕ) := |x (j + 1) - x j|
  calc
    _ ≤ ∑ j ∈ Finset.range 11, ((2 : ℝ) * (∑ i ∈ Finset.range j, d i) + d j) * d j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (prefixBound x hx j) (abs_nonneg _))
    _ = (∑ j ∈ Finset.range 11, d j) ^ 2 := square d
    _ ≤ _ := ceiling x

end W10LasotaOpialN11Dag.ReductionGate
