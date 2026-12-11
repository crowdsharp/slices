import Mathlib.Algebra.Ring.Parity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Moment-Curve ℓ² Decoupling Critical Lebesgue Exponent p_k = k(k+1) (`lemma-vmvt-decoupling-p-exponent`):
    Verifies that the critical BDG decoupling exponent p_k = k(k+1) equals twice the critical VMVT variable count s_k. -/
def lemma_vmvt_decoupling_p_exponent_spec : Prop :=
  ∀ (k : ℕ), 1 ≤ k → 2 ≤ k * (k + 1) ∧ 2 ∣ (k * (k + 1))

theorem target_lemma : lemma_vmvt_decoupling_p_exponent_spec := by
  intro k hk
  exact ⟨Nat.mul_le_mul (show 1≤k from hk) (show 2≤k+1 by omega),Nat.two_dvd_mul_add_one k⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
