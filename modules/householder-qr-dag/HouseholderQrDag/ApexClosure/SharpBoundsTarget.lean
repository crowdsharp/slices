import HouseholderQrDag.Specs
import HouseholderQrDag.ReflectionNormPreservationAdapter
import HouseholderQrDag.ReflectionInvolutionAdapter
import HouseholderQrDag.SignedHouseholderVectorWitness
import HouseholderQrDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def householderApply {n : ℕ} (v y : Fin n → ℝ) : Fin n → ℝ :=
  let vv : ℝ := ∑ i : Fin n, (v i) ^ 2
  let vy : ℝ := ∑ i : Fin n, v i * y i
  fun i => y i - (2 * vy / vv) * v i

def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ x : Fin n → ℝ, (∃ i : Fin n, x i ≠ 0) →
      ∃ v : Fin n → ℝ,
        (∑ i : Fin n, (v i) ^ 2 ≠ 0) ∧
        (∀ y : Fin n → ℝ, ∑ i : Fin n, (householderApply v y i) ^ 2 = ∑ i : Fin n, (y i) ^ 2) ∧
        (∀ y : Fin n → ℝ, householderApply v (householderApply v y) = y) ∧
        (∀ i : Fin n, i.val > 0 → householderApply v x i = 0)

theorem target_theorem : target_conjecture :=
  HouseholderQrDag.ReductionGate.reduction_gate_ok
    HouseholderQrDag.ReflectionNormPreservationAdapter.reflection_norm_preservation_ok
    HouseholderQrDag.ReflectionInvolutionAdapter.reflection_involution_ok
    HouseholderQrDag.SignedHouseholderVectorWitness.signed_householder_vector_ok

#print axioms target_theorem

end SharpBounds
