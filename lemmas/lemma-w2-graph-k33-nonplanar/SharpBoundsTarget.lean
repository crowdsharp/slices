import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- K_{3,3} Zarankiewicz Crossing Positivity Z(3, 3) = 1. -/
noncomputable def lemma_w2_graph_k33_nonplanar_spec : Prop :=
  (3 / 2) * ((3 - 1) / 2) * (3 / 2) * ((3 - 1) / 2) = 1

theorem target_lemma : lemma_w2_graph_k33_nonplanar_spec := by
  norm_num [lemma_w2_graph_k33_nonplanar_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
