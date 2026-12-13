import AbelSummationDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
namespace AbelSummationDag.AbelOscillationEnvelopeWitness
open AbelSummationDag.Specs
set_option maxHeartbeats 400000 in
theorem abel_oscillation_envelope_ok : AbelOscillationEnvelopeWitnessSpec := by
  intro n a b M _ hbound hstep hlast
  have hterms : (∑ k ∈ Finset.range n, |partialSumSeq a k * (b (k + 1) - b k)|) ≤
      ∑ k ∈ Finset.range n, M * (b k - b (k + 1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hstep k hk')), neg_sub]
    exact mul_le_mul_of_nonneg_right (hbound k (Nat.le_of_lt hk'))
      (sub_nonneg.mpr (hstep k hk'))
  have htail :
      |∑ k ∈ Finset.range n, partialSumSeq a k * (b (k + 1) - b k)| ≤
      M * (b 0 - b n) := by
    rw [← Finset.sum_range_sub' b n, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hterms
  have hend : |partialSumSeq a n * b n| ≤ M * b n := by
    rw [abs_mul, abs_of_nonneg hlast]
    exact mul_le_mul_of_nonneg_right (hbound n le_rfl) hlast
  calc
    _ ≤ |partialSumSeq a n * b n| +
        |∑ k ∈ Finset.range n, partialSumSeq a k * (b (k + 1) - b k)| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ M * b n + M * (b 0 - b n) := add_le_add hend htail
    _ = M * b 0 := by rw [mul_sub]; abel
#print axioms abel_oscillation_envelope_ok
end AbelSummationDag.AbelOscillationEnvelopeWitness
