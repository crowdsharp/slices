import CompressedSensingCoherenceDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- Adapts the sparse-support estimate from albenweeks's CrowdSharp lemma #4915. -/
namespace CompressedSensingCoherenceDag.SparseSupportStrictHalfL1Witness

theorem sparse_half_l1_ok : Specs.SparseSupportStrictHalfL1WitnessSpec := by
  intro N s μ h S _ hμ hsmall hcard hnonzero hpoint
  let total := ∑ j : Fin N, |h j|
  have htotal : 0 < total := by
    obtain ⟨j, hj⟩ := hnonzero
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr hj⟩
  have hsum : (1 + μ) * (∑ j ∈ S, |h j|) ≤ (s : ℝ) * (μ * total) := calc
    _ = ∑ j ∈ S, (1 + μ) * |h j| := Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ S, μ * total := Finset.sum_le_sum (fun j _ => hpoint j)
    _ = (S.card : ℝ) * (μ * total) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hμ htotal.le)
  have hfactor : 0 < 1 + μ := by linarith only [hμ]
  have hstrict : (2 * (s : ℝ) * μ) * total < (1 + μ) * total :=
    mul_lt_mul_of_pos_right (by linarith only [hsmall]) htotal
  apply (mul_lt_mul_iff_of_pos_left hfactor).mp
  linarith only [hstrict, hsum]

#print axioms sparse_half_l1_ok
end CompressedSensingCoherenceDag.SparseSupportStrictHalfL1Witness
