import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Symmetry of Discrete Torus Diameter diam(C_m □ C_n) = diam(C_n □ C_m). -/
noncomputable def lemma_w5_graph_torus_diam_sym_spec : Prop :=
  ∀ m n : ℕ, m / 2 + n / 2 = n / 2 + m / 2

theorem target_lemma : lemma_w5_graph_torus_diam_sym_spec := by
  intro m n
  exact Nat.add_comm _ _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
