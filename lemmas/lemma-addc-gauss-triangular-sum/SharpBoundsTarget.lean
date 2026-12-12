import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gauss Triangular Identity: 2 · ∑_{i=0}^n i = n(n + 1)
CrowdSharp Structural Lemma `lemma-addc-gauss-triangular-sum` (Additive Combinatorics — `summit-additive-sumsets-cauchy-davenport`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-gauss-triangular-sum`. -/
def addc_gauss_triangular_sum : Prop :=
  ∀ n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1)

theorem target_lemma : addc_gauss_triangular_sum := by
  intro n
  rw [Nat.mul_comm 2,Finset.sum_range_id_mul_two]
  simp [Nat.mul_comm]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
