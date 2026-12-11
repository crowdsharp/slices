import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- ψ_5(n) > 0 -/
noncomputable def lemma_w16_dedekind_psi5_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ 5 * ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 5))

theorem target_lemma : lemma_w16_dedekind_psi5_pos_spec := by
  intro n hn
  have h : 1 ≤ ∏ p ∈ n.primeFactors, (1+(1:ℝ)/(p:ℝ)^5) := by
    apply Finset.one_le_prod₀
    intro p _
    exact le_add_of_nonneg_right (by positivity)
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact mul_pos (pow_pos hn' 5) (lt_of_lt_of_le zero_lt_one h)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
