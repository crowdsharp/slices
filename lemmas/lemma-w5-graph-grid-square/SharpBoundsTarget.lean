import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Square Grid P_n □ P_n Has Exactly 2n(n - 1) Edges. -/
noncomputable def lemma_w5_graph_grid_square_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 * n * n - n - n = 2 * n * (n - 1)

theorem target_lemma : lemma_w5_graph_grid_square_spec := by
  intro n hn
  have he : 2*n*n = 2*n*(n-1)+n+n := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
