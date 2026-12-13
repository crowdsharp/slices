import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Cocktail Party Edge Count Divisible by 4. -/
noncomputable def lemma_w9_cocktail_even_edges_spec : Prop :=
  ∀ n : ℕ, 4 ∣ 2 * n * (n - 1) * 2

theorem target_lemma : lemma_w9_cocktail_even_edges_spec := by
  intro n
  exact ⟨n * (n - 1), by ring⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
