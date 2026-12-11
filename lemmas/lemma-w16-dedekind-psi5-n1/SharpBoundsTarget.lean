import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace CrowdSharp.Lemmas

/-- ψ_5(1) = 1 -/
noncomputable def lemma_w16_dedekind_psi5_n1_spec : Prop :=
  (1 : ℝ) ^ 5 * ∏ p ∈ (1 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 5)) = 1

theorem target_lemma : lemma_w16_dedekind_psi5_n1_spec := by
  unfold lemma_w16_dedekind_psi5_n1_spec
  have hp : (1:ℕ).primeFactors = ∅ := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
