import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Non-Empty Kneser Graph Chromatic Lower Bound n - 2k + 2 ≥ 2. -/
noncomputable def lemma_w2_graph_kneser_chi_ge2_spec : Prop :=
  ∀ n k : ℕ, 2 * k ≤ n → 2 ≤ n - 2 * k + 2

theorem target_lemma : lemma_w2_graph_kneser_chi_ge2_spec := by
  intro n k hk
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
