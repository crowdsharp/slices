import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_nullspace_property_to_l1_uniqueness/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Strict L₁ Nullspace Property Implies Unique Basis-Pursuit Recovery (`lemma-nullspace-property-to-l1-uniqueness`): Standalone reverse-triangle L₁ lemma converting the strict nullspace property directly into unique L₁ minimization. -/
def lemma_nullspace_property_to_l1_uniqueness_spec : Prop :=
  ∀ (N : ℕ) (x h : Fin N → ℝ) (S : Finset (Fin N)),
    (∀ j : Fin N, j ∉ S → x j = 0) →
    (∑ j ∈ S, |h j|) < (∑ j ∈ Finset.univ \ S, |h j|) →
    (∑ j : Fin N, |x j|) < (∑ j : Fin N, |x j + h j|)

private theorem strictL1 (N : ℕ) (x h : Fin N → ℝ) (S : Finset (Fin N))
    (hsupp : ∀ j : Fin N, j ∉ S → x j = 0)
    (hnull : (∑ j ∈ S, |h j|) < ∑ j ∈ Finset.univ \ S, |h j|) :
    (∑ j : Fin N, |x j|) < ∑ j : Fin N, |x j + h j| := by
  classical
  let U := (Finset.univ : Finset (Fin N)) \ S
  have hzero : (∑ j ∈ U, |x j|) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hsupp j (Finset.mem_sdiff.mp hj).2, abs_zero]
  have hrest : (∑ j ∈ U, |x j + h j|) = ∑ j ∈ U, |h j| := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsupp j (Finset.mem_sdiff.mp hj).2, zero_add]
  have hlocal : (∑ j ∈ S, |x j|) ≤ (∑ j ∈ S, |x j + h j|) + ∑ j ∈ S, |h j| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    calc
      |x j| = |x j + h j - h j| := by rw [add_sub_cancel_right]
      _ ≤ |x j + h j| + |h j| := abs_sub _ _
  have hsX := Finset.sum_sdiff (f := fun j => |x j|) (Finset.subset_univ S)
  have hsC := Finset.sum_sdiff (f := fun j => |x j + h j|) (Finset.subset_univ S)
  change (∑ j ∈ U, |x j|) + (∑ j ∈ S, |x j|) = ∑ j : Fin N, |x j| at hsX
  change (∑ j ∈ U, |x j + h j|) + (∑ j ∈ S, |x j + h j|) = ∑ j : Fin N, |x j + h j| at hsC
  change (∑ j ∈ S, |h j|) < ∑ j ∈ U, |h j| at hnull
  rw [hzero] at hsX
  rw [hrest] at hsC
  linarith only [hnull, hlocal, hsX, hsC]

theorem target_lemma : lemma_nullspace_property_to_l1_uniqueness_spec := by
  exact strictL1

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
