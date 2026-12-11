import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace CrowdSharp.Lemmas

/-- ψ_4(2) = 2^4 + 1 -/
noncomputable def lemma_w16_dedekind_psi4_p2_spec : Prop :=
  (2 : ℝ) ^ 4 * ∏ p ∈ (2 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 4)) = (2 : ℝ) ^ 4 + 1

theorem target_lemma : lemma_w16_dedekind_psi4_p2_spec := by
  unfold lemma_w16_dedekind_psi4_p2_spec
  have hp : (2:ℕ).primeFactors = {2} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
