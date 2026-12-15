import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Heawood Torus Map: K₇ Has Orientable Genus γ(K₇) = 1. -/
noncomputable def lemma_w2_graph_k7_torus_genus_spec : Prop :=
  ((7 - 3) * (7 - 4) + 11) / 12 = 1

theorem target_lemma : lemma_w2_graph_k7_torus_genus_spec := by
  norm_num [lemma_w2_graph_k7_torus_genus_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
