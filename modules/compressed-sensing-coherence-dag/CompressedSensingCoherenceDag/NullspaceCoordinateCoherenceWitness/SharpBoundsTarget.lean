import CompressedSensingCoherenceDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace CompressedSensingCoherenceDag.NullspaceCoordinateCoherenceWitness

/- Adapts the Gram-matrix coordinate argument from the albenweeks lemma #4915. -/
theorem nullspace_coord_coh_ok : Specs.NullspaceCoordinateCoherenceWitnessSpec := by
  intro m N μ Φ h _ hunit hcoh hzero j
  let G (j k : Fin N) := ∑ r : Fin m, Φ r j * Φ r k
  let total := ∑ k : Fin N, |h k|
  let U := (Finset.univ : Finset (Fin N)).erase j
  have hzeroG : ∑ k : Fin N, G j k * h k = 0 := by
    simp only [G, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    simp only [mul_assoc, ← Finset.mul_sum, hzero, mul_zero]
  have hd : G j j = 1 := by simpa only [G, pow_two] using hunit j
  have hs := Finset.sum_erase_add Finset.univ (fun k : Fin N => G j k * h k) (Finset.mem_univ j)
  rw [hd, one_mul, hzeroG] at hs
  have habs : |h j| = |∑ k ∈ U, G j k * h k| := by
    simpa only [abs_neg] using congrArg abs (eq_neg_of_add_eq_zero_right hs)
  have hoff : (∑ k ∈ U, |h k|) = total - |h j| := eq_sub_of_add_eq
    (Finset.sum_erase_add Finset.univ (fun k : Fin N => |h k|) (Finset.mem_univ j))
  have hbound : |h j| ≤ μ * (total - |h j|) := calc
    _ = |∑ k ∈ U, G j k * h k| := habs
    _ ≤ ∑ k ∈ U, |G j k * h k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ U, μ * |h k| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      exact mul_le_mul_of_nonneg_right (hcoh j k hne.symm) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hoff]
  linarith only [hbound]

#print axioms nullspace_coord_coh_ok
end CompressedSensingCoherenceDag.NullspaceCoordinateCoherenceWitness
