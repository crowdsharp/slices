import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Crown Edges Strictly Less Than K_{n,n}. -/
noncomputable def lemma_w10_crown_le_bipartite_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → n * (n - 1) < n * n

theorem target_lemma : lemma_w10_crown_le_bipartite_spec := by
  intro n hn
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
