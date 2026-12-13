import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Symmetry of Zarankiewicz Crossing Formula Z(m, n) = Z(n, m). -/
noncomputable def lemma_w2_graph_zarankiewicz_sym_spec : Prop :=
  ∀ m n : ℕ, (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) = (n / 2) * ((n - 1) / 2) * (m / 2) * ((m - 1) / 2)

theorem target_lemma : lemma_w2_graph_zarankiewicz_sym_spec := by
  intro m n
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
