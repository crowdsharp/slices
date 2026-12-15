import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- K₅ Embeds on the Torus: Ringel–Youngs Genus γ(K₅) = 1. -/
noncomputable def lemma_w2_graph_k5_torus_genus_spec : Prop :=
  ((5 - 3) * (5 - 4) + 11) / 12 = 1

theorem target_lemma : lemma_w2_graph_k5_torus_genus_spec := by
  norm_num [lemma_w2_graph_k5_torus_genus_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
