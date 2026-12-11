import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete Bipartite K_{n,n} First Zagreb M₁(K_{n,n}) n=3 -/
noncomputable def lemma_w16_knn_zagreb1_next_spec : Prop :=
  (2 * ((3 : ℝ) ^ 3)) = (54 : ℝ)

theorem target_lemma : lemma_w16_knn_zagreb1_next_spec := by
  norm_num [lemma_w16_knn_zagreb1_next_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
