import Mathlib.Data.Nat.Choose.Central

namespace CrowdSharp.Lemmas

/-- Catalan Integrality: (n + 1) Divides C(2n, n). -/
noncomputable def lemma_comb_central_binom_div_n1_spec : Prop :=
  ∀ n : ℕ, (n + 1) ∣ Nat.choose (2 * n) n

theorem target_lemma : lemma_comb_central_binom_div_n1_spec := by
  intro n
  exact Nat.succ_dvd_centralBinom n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
