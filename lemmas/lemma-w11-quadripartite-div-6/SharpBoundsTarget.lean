import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Balanced 4-Partite Edge Count Divisible by 6. -/
noncomputable def lemma_w11_quadripartite_div_6_spec : Prop :=
  ∀ n : ℕ, 6 ∣ 6 * n ^ 2

theorem target_lemma : lemma_w11_quadripartite_div_6_spec := by
  intro n
  exact ⟨n^2, rfl⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
