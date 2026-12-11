import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- ψ_4(n) ≥ n^4 -/
noncomputable def lemma_w16_dedekind_psi4_ge_nk_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 * ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 4))

theorem target_lemma : lemma_w16_dedekind_psi4_ge_nk_spec := by
  intro n hn
  have h : 1 ≤ ∏ p ∈ n.primeFactors, (1+(1:ℝ)/(p:ℝ)^4) := by
    apply Finset.one_le_prod₀
    intro p _
    exact le_add_of_nonneg_right (by positivity)
  simpa only [mul_one] using (mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^4 by positivity))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
