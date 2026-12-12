import Mathlib.Data.Nat.Choose.Central


namespace CrowdSharp.Lemmas

/-- Central Binomial Induction Ratio: C(2(n+1), n+1) / C(2n, n) = 4(2n+1)/(2n+2) -/
noncomputable def lemma_central_binom_ratio_spec : Prop :=
  ∀ n : ℕ, (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n

theorem target_lemma : lemma_central_binom_ratio_spec := by
  intro n
  exact Nat.succ_mul_centralBinom_succ n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
