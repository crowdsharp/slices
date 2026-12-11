import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- C(5n,n) ≤ 2^5n -/
noncomputable def lemma_w16_binom_5n_n_le_pow_spec : Prop :=
  ∀ n : ℕ, ((Nat.choose (5 * n) n) : ℝ) ≤ (2 : ℝ) ^ (5 * n)

theorem target_lemma : lemma_w16_binom_5n_n_le_pow_spec := by
  intro n
  exact_mod_cast Nat.choose_le_two_pow (5*n) n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
