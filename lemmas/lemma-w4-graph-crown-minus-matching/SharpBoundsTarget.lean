import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Crown Graph Plus Perfect Matching Equals Complete Bipartite K_{n,n}. -/
noncomputable def lemma_w4_graph_crown_minus_matching_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → n * (n - 1) + n = n ^ 2

theorem target_lemma : lemma_w4_graph_crown_minus_matching_spec := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [Nat.add_sub_cancel]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
