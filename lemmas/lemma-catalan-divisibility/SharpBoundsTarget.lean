import Mathlib.Data.Nat.Choose.Central


namespace CrowdSharp.Lemmas

/-- Catalan Integrality Identity: (n + 1) | C(2n, n) -/
noncomputable def lemma_catalan_divisibility_spec : Prop :=
  ∀ n : ℕ, (n + 1) ∣ Nat.choose (2 * n) n

theorem target_lemma : lemma_catalan_divisibility_spec := by
  intro n
  exact Nat.succ_dvd_centralBinom n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
