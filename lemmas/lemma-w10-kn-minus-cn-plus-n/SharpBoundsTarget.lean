import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- K_n - C_n Plus Cycle Recovers Complete Graph. -/
noncomputable def lemma_w10_kn_minus_cn_plus_n_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → n * (n - 3) / 2 + n = n * (n - 1) / 2

theorem target_lemma : lemma_w10_kn_minus_cn_plus_n_spec := by
  intro n hn
  have hstep : n - 1 = (n - 3) + 2 := by omega
  rw [hstep, Nat.mul_add]
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
