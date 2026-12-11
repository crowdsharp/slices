import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace CrowdSharp.Lemmas

/-- ψ_5(3) = 3^5 + 1 -/
noncomputable def lemma_w16_dedekind_psi5_p3_spec : Prop :=
  (3 : ℝ) ^ 5 * ∏ p ∈ (3 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 5)) = (3 : ℝ) ^ 5 + 1

theorem target_lemma : lemma_w16_dedekind_psi5_p3_spec := by
  unfold lemma_w16_dedekind_psi5_p3_spec
  have hp : (3:ℕ).primeFactors = {3} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
